module

public import Whitefoot.DescribeProof.Expressions.HolderReads
public import Whitefoot.DescribeProof.Forms.SpentRows
public import Whitefoot.DescribeProof.Forms.Walks
public import Whitefoot.OwnProofs.ReferencePlaces

/-!
# A row that exchanges two places over held values (part L8, #2124)

A second row may evaluate several expressions, one of which consumes a held
binding and another of which exchanges two places [OP-11]. The exchange writes
the two values it read, and a value that is a reference is bound by its write.
What a row reads as a reference is a whole binding (`reference_place`), whose
reference is valid there (`row_reads_valid`). So where no valid reference goes
into the held binding, neither value does (`reads_off`), and nor does what the
exchange writes (`stays_exchange`).

A part of the row either keeps a binding that no valid reference goes into so
(`StaysOff`), or comes to that whatever it starts from, as it consumes the binding
(`ComesOff`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

section Rows

variable {P : Type} (m : Machine P) (s : StrandId) (r : StrandReach) (start : Row P) (X : Root)

/-- Wherever the row from `start` comes to stand as this one, with no valid
reference into `X`, none goes there once it ends. -/
def StaysOff (row : Row P) : Prop := ∀ u acc, RowPrefix r start m.store row u acc →
  Unselected (m.emit s (acc.map RowEvent.toEvKind)).trace X →
  ∀ t events c, execRow r row u acc = .ok t events c → Unselected (m.emit s (events.map RowEvent.toEvKind)).trace X

/-- The same from any store and records. -/
def ComesOff (row : Row P) : Prop := ∀ u acc, RowPrefix r start m.store row u acc →
  ∀ t events c, execRow r row u acc = .ok t events c → Unselected (m.emit s (events.map RowEvent.toEvKind)).trace X

/-- A value the row reads next, with no valid reference into `X`, is no
reference into `X`. -/
def ReadsOff : Prop := ∀ (p : Place) (k : Held → Row P) (u : Store) (acc : List RowEvent),
  RowPrefix r start m.store (.read p k) u acc → Unselected (m.emit s (acc.map RowEvent.toEvKind)).trace X →
  ∀ t events c, execRow r (.read p k) u acc = .ok t events c → ∀ v ts, u.get? p = some v → v.targets = some ts →
    ∀ q, q ∈ ts ∨ q ∈ v.support.places → q.root ≠ X

variable {m s r start X}

theorem stays_stops {row : Row P} (stops : Stops r row) : StaysOff m s r start X row :=
  fun _ _ _ _ t events c ran => absurd ran (stops _ _ t events c)

/-- An access that binds nothing leaves the root as it was. -/
theorem unselected_access {acc : List RowEvent} (un : Unselected (m.emit s (acc.map RowEvent.toEvKind)).trace X)
    (a : Access) (v : Option Held) :
    Unselected (m.emit s ((acc ++ [RowEvent.access a v]).map RowEvent.toEvKind)).trace X :=
  unselected_records m s _ un fun _ _ _ mem => nomatch List.mem_singleton.1 mem

/-- A row that puts no reference anywhere. -/
theorem stays_quiet {row : Row P} (quiet : Quiet r row) : StaysOff m s r start X row := by
  intro u acc _ un t events c ran
  obtain ⟨more, rfl, silent⟩ := quiet _ _ _ _ _ ran
  exact unselected_records m s more un fun _ _ _ mem => (silent _ mem trivial).elim

theorem stays_operands : OperandRelation (fun (row _ : Row P) => StaysOff m s r start X row) where
  outside why := stays_stops (stops_outside why)
  read := by
    intro p k _ next u acc path un t events c ran
    obtain ⟨a, h, _, move, rest⟩ := read_move ran
    exact next h _ _ (path.step move) (unselected_access un _ _) _ _ _ rest
  consume := by
    intro p k _ mark next u acc path un t events c ran
    obtain ⟨a, h, w, s', _, move, rest⟩ := consume_move ran
    exact next h _ _ (path.step move) (unselected_access un _ _) _ _ _ rest

theorem comes_operands : OperandRelation (fun (row _ : Row P) => ComesOff m s r start X row) where
  outside why := fun _ _ _ t events c ran => absurd ran (stops_outside why _ _ t events c)
  read := by
    intro p k _ next u acc path t events c ran
    obtain ⟨a, h, _, move, rest⟩ := read_move ran
    exact next h _ _ (path.step move) _ _ _ rest
  consume := by
    intro p k _ mark next u acc path t events c ran
    obtain ⟨a, h, w, s', _, move, rest⟩ := consume_move ran
    exact next h _ _ (path.step move) _ _ _ rest

/-- `read_move` with the value that was there. -/
theorem read_holds {p : Place} {k : Held → Row P} {u t : Store} {acc events : List RowEvent} {c : Control P}
    (straight : r.redirect = []) (ran : execRow r (.read p k) u acc = .ok t events c) :
    ∃ v, u.get? p = some v ∧
      RowAdvance r (.read p k) u { kind := .read, place := p } [.access { kind := .read, place := p } none] (k v) u ∧
      execRow r (k v) u (acc ++ [.access { kind := .read, place := p } none]) = .ok t events c := by
  rw [execRow] at ran
  dsimp only at ran
  split at ran
  · rename_i hd hg
    rw [straight] at hd hg ran
    exact ⟨_, hg, .read (by rw [straight]; rfl) hd hg, ran⟩
  · cases ran

/-- What a write binds is what the value it writes selects. -/
theorem write_off {v : Held} (off : ∀ ts, v.targets = some ts → ∀ q, q ∈ ts ∨ q ∈ v.support.places → q.root ≠ X)
    (a : Access) (p : Place) :
    ∀ b ts base, RowEvent.refBind b ts base ∈ RowEvent.ofWrite a p v → ∀ q, q ∈ ts ∨ q ∈ base.places → q.root ≠ X := by
  intro b ts base mem
  unfold RowEvent.ofWrite at mem
  split at mem
  · rename_i targets
    rcases List.mem_cons.1 mem with is | mem
    · cases is
    · cases List.mem_singleton.1 mem
      exact off _ targets
  · cases List.mem_singleton.1 mem

theorem comes_exchange (straight : r.redirect = []) {p q : Place} {next : Row P}
    (rest : ComesOff m s r start X next) : ComesOff m s r start X (.exchange p q next) := by
  intro u acc path t events c ran
  unfold Row.exchange at path ran
  obtain ⟨_, _, _, one, ran⟩ := read_move ran
  obtain ⟨_, _, _, two, ran⟩ := read_move ran
  obtain ⟨_, three, ran⟩ := write_move straight ran
  obtain ⟨_, four, ran⟩ := write_move straight ran
  exact rest _ _ ((((path.step one).step two).step three).step four) _ _ _ ran

/-- An exchange writes the two values it read, neither of them a reference into
`X`. -/
theorem stays_exchange (straight : r.redirect = []) (reads : ReadsOff m s r start X) {p q : Place} {next : Row P}
    (rest : StaysOff m s r start X next) : StaysOff m s r start X (.exchange p q next) := by
  intro u acc path un t events c ran
  unfold Row.exchange at path ran
  obtain ⟨a, there, one, ran'⟩ := read_holds straight ran
  have offA := fun ts => reads _ _ _ _ path un _ _ _ ran a ts there
  have un := unselected_access un { kind := .read, place := p } none
  have path := path.step one
  obtain ⟨b, there, two, ran''⟩ := read_holds straight ran'
  have offB := fun ts => reads _ _ _ _ path un _ _ _ ran' b ts there
  have un := unselected_access un { kind := .read, place := q } none
  have path := path.step two
  obtain ⟨_, three, ran⟩ := write_move straight ran''
  have un := unselected_records m s _ un (write_off offB { kind := .write, place := p } p)
  obtain ⟨_, four, ran⟩ := write_move straight ran
  have un := unselected_records m s _ un (write_off offA { kind := .write, place := q } q)
  exact rest _ _ ((path.step three).step four) un _ _ _ ran

/-- A walk that consumes the binding, before a row that keeps it. -/
theorem comes_walk {α : Type} {act : ActId} {y : String} {W : (α → Row P) → Row P} {k : α → Row P}
    (recording : m.record = true) (walks : Ends r W)
    (spends : ∀ ctl, Spends r (.binding act y) (W fun _ => .finish ctl))
    (rest : ∀ x, StaysOff m s r start (.binding act y) (k x)) : ComesOff m s r start (.binding act y) (W k) := by
  intro u acc path t events c ran
  obtain ⟨fin, walk, pass⟩ := walks u
  cases fin with
  | stops why =>
    have walk : ∀ k acc, execRow r (W k) u acc = .stuck why := walk
    rw [walk] at ran
    cases ran
  | gives u' records x =>
    have walk : ∀ k acc, execRow r (W k) u acc = execRow r (k x) u' (acc ++ records) := walk
    have pass : ∀ k, RowPrefix r (W k) u (k x) u' records := pass
    rw [walk] at ran
    have alone : execRow r (W fun _ => .finish c) u acc = .ok u' (acc ++ records) c := by
      rw [walk]
      rfl
    obtain ⟨pre, v, more, split, silent⟩ := spends c _ _ _ _ _ alone
    refine rest x _ _ (prefix_after path (pass k)) ?_ _ _ _ ran
    rw [split]
    exact unselected_emit recording rfl rfl rfl rfl silent

end Rows

/-! ## The expressions of a row -/

section Expressions

variable {P : Type} {r : StrandReach} {act : ActId} {scope : List (String × String)} {prm : RowParams}
  {src : Source} {fuel : Nat} {x y : String}

/-- What holds of the accesses of operands and of an exchange holds of an
expression. -/
theorem expr_holds {Q : Row P → Prop} (rel : OperandRelation fun (row _ : Row P) => Q row) {value : Tree}
    {k : Held → Row P} (exchange : ∀ a b, Q (.exchange a b (k (.owned .unit)))) (rest : ∀ h, Q (k h)) :
    Q (withExpr prm src act scope fuel value k) := by
  have out : ∀ why, Q (.outside why) := rel.outside
  have many : ∀ (ns : List Tree) (l : List Held → Row P), (∀ hs, Q (l hs)) →
      Q (withAtoms prm src act scope fuel ns l) := fun ns l h => rel.atoms prm src act scope fuel ns l l h
  have result : ∀ (hs : List Held) (op : List Owned → Except String Owned), Q (match ownedAll hs with
      | some vs => fromResult (op vs) k
      | none => .outside "an operation on a reference") := by
    intro hs op
    split
    · unfold fromResult
      split
      · exact rest _
      · exact out _
    · exact out _
  unfold withExpr
  dsimp only
  split
  · next a op b kids => exact many _ _ fun hs => result hs (prm.operation (String.join (op.tokens.map Tok.text)) [])
  · next ak kids => exact (rel.operands prm src act scope fuel).1 _ k k rest
  · next row tail kids =>
    exact many _ _ fun hs => result hs (prm.operation (String.join (row.tokens.map Tok.text)) [])
  · next ck kids =>
    split
    · next row _ => exact many _ _ fun hs => result hs (prm.operation row (callTargs ck))
    · refine many _ _ fun hs => ?_
      split
      · exact out _
      · split
        · exact rest _
        · exact out _
    · refine many _ _ fun hs => ?_
      split
      · exact exchange _ _
      · exact out _
    all_goals exact out _
  · exact out _

theorem ends_atoms (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) :
    ∀ ns : List Tree, Ends (P := P) r (withAtoms prm src act scope fuel ns)
  | [] => Ends.gives []
  | n :: ns => by
    show Ends r fun k : List Held → Row P => withAtom prm src act scope fuel n fun h =>
      withAtoms prm src act scope fuel ns fun hs => k (h :: hs)
    exact (ends_atom prm src act scope fuel n).andThen
      (V := fun h k => withAtoms prm src act scope fuel ns fun hs => k (h :: hs)) fun h =>
        (ends_atoms prm src act scope fuel ns).andThen (V := fun hs k => k (h :: hs)) fun hs => Ends.gives (h :: hs)

variable {m : Machine P} {s : StrandId} {start : Row P} {X : Root}

theorem stays_expr (straight : r.redirect = []) (reads : ReadsOff m s r start X) {value : Tree} {k : Held → Row P}
    (rest : ∀ h, StaysOff m s r start X (k h)) :
    StaysOff m s r start X (withExpr prm src act scope fuel value k) :=
  expr_holds stays_operands (fun _ _ => stays_exchange straight reads (rest _)) rest

theorem stays_exprs (straight : r.redirect = []) (reads : ReadsOff m s r start X) :
    ∀ {es : List Tree} {k : List Held → Row P}, (∀ hs, StaysOff m s r start X (k hs)) →
      StaysOff m s r start X (withExprs prm src act scope fuel es k)
  | [], _, rest => rest []
  | e :: es, k, rest => by
    show StaysOff m s r start X (withExpr prm src act scope fuel e fun h =>
      withExprs prm src act scope fuel es fun hs => k (h :: hs))
    exact stays_expr straight reads fun h => stays_exprs straight reads fun hs => rest (h :: hs)

/-- An expression that uses a held binding consumes it, and what it exchanges
after that is no reference into the binding. -/
theorem comes_expr (recording : m.record = true) (straight : r.redirect = [])
    (reads : ReadsOff m s r start (.binding act y)) (there : scope.lookup x = some y) {value : Tree}
    (used : ∃ a ∈ operandsOf value, UsesSlot x a) {k : Held → Row P}
    (rest : ∀ h, StaysOff m s r start (.binding act y) (k h)) :
    ComesOff m s r start (.binding act y) (withExpr prm src act scope fuel value k) := by
  by_cases swaps : ∃ ck, value.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .exchange
  · obtain ⟨ck, kids, is⟩ := swaps
    have operands : operandsOf value = (callArgs ck).map (·.2) := by simp only [operandsOf, kids]
    rw [operands] at used
    simp only [withExpr, kids, is]
    refine comes_walk recording (ends_atoms prm src act scope fuel _)
      (fun ctl => spends_slots straight there used fun _ => quiet_finish ctl) fun hs => ?_
    split
    · exact stays_exchange straight reads (rest _)
    · exact stays_stops (stops_outside _)
  · refine comes_walk recording (ends_expr prm src act scope fuel value) (fun ctl => ?_) rest
    refine spends_expression straight there used (fun ck kids is => swaps ⟨ck, kids, is⟩)
      (fun _ => quiet_finish ctl) fun ak atom => ?_
    have operands : operandsOf value = [.node "atom" ak] := by simp only [operandsOf, atom]
    obtain ⟨a, inside, uses⟩ := used
    rw [operands] at inside
    rw [List.mem_singleton.1 inside] at uses
    exact spends_slot straight there uses fun _ => quiet_finish ctl

/-- Expressions one of which uses a held binding leave no valid reference into
it, where what follows them puts none there. -/
theorem comes_exprs (recording : m.record = true) (straight : r.redirect = [])
    (reads : ReadsOff m s r start (.binding act y)) (there : scope.lookup x = some y) :
    ∀ {es : List Tree}, (∃ e ∈ es, ∃ a ∈ operandsOf e, UsesSlot x a) → ∀ {k : List Held → Row P},
      (∀ hs, StaysOff m s r start (.binding act y) (k hs)) →
      ComesOff m s r start (.binding act y) (withExprs prm src act scope fuel es k)
  | [], ⟨_, mem, _⟩, _, _ => absurd mem List.not_mem_nil
  | e :: es, ⟨e', mem, used⟩, k, rest => by
    show ComesOff m s r start _ (withExpr prm src act scope fuel e fun h =>
      withExprs prm src act scope fuel es fun hs => k (h :: hs))
    rcases List.mem_cons.1 mem with is | among
    · rw [is] at used
      exact comes_expr recording straight reads there used fun h =>
        stays_exprs straight reads fun hs => rest (h :: hs)
    · have later : ∀ h, ComesOff m s r start (.binding act y)
          (withExprs prm src act scope fuel es fun hs => k (h :: hs)) := fun h =>
        comes_exprs recording straight reads there ⟨e', among, used⟩ fun hs => rest (h :: hs)
      exact expr_holds comes_operands (fun _ _ => comes_exchange straight (later _)) later

end Expressions

/-! ## What the rows of an accepted program read -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt}

/-- **A row of an accepted program that runs to its end reads no reference into
a root that no valid reference goes into.** -/
theorem reads_off (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ordinary : (R.code src).preparationNames f.point = none) (ready : Ready m s f)
    (found : m.strand? s = some strand) (plain : strand.reach.redirect = []) (X : Root) :
    ReadsOff m s strand.reach (Code.rowAt (R.code src) f.point f.act) X := by
  intro p k u acc path un t events c ran v ts get targets
  letI := R.bodyTypes src
  obtain ⟨good, run⟩ := row_runs (h.runsAt free reach) ready found
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  have whole : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c :=
    (CutRow.path_runs path).trans ran
  have result : (w.realized src env start received).result m strand f = .ok t events c := whole
  obtain ⟨fn, j, body, node, input, out, at_⟩ := SharesKept.at_of good run result
  let d := SharesKept.contextOf good (h.runsAt free reach).landed.run run stack result at_
  let part := RowPart.ofPrefix good (h.tries free).attempts run at_.point at_.body at_.atNode at_.state path
  obtain ⟨more, grown⟩ := own_execRow_extends _ _ _ _ _ _ _ ran
  have starts : (Row.read p k).attempt strand.reach = .access { kind := .read, place := p } none := by
    rw [Row.attempt, plain]
    rfl
  obtain ⟨x, is⟩ : ∃ x, p = Place.binding f.act x :=
    ReferencePlaces.reference_place part
      (fun r ts base mem => ReferencePlaces.recorded_variable d (by
        show RowEvent.refBind r ts base ∈ events
        rw [grown]
        exact List.mem_append_left _ mem))
      starts (by simp) get targets
  rw [← Others.read_ready (h.runsAt free reach).toLandsAt ready] at is
  subst is
  have valid := (row_reads_valid (h.runsAt free reach) (h.tries free) ordinary ready found path (kind := .read) (by decide) starts get).resolve_left
    fun none_ => by
      rw [targets] at none_
      cases none_
  have logged := ExitHistory.recordedCut good s path fun a value mem claim => by
    have owned := CutRow.claims_owned (d := part) a (some value) mem claim
    exact Option.isNone_iff_eq_none.1 owned
  have there : u.root? (.binding f.readAct x) = some v := get
  obtain ⟨i, _, last, _⟩ := logged _ _ _ there targets
  rw [after_trace] at last
  exact un _ i ts v.support last valid

end Kernel.FormsProof
