module

public import Whitefoot.DescribeProof.Expressions.Calls
public import Whitefoot.DescribeProof.Expressions.OperationRest
public import Whitefoot.DescribeProof.Forms.ArgumentPresence
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.RowActsStatements.InPlaceTargets

/-!
# A call's row that stops for an operation (#2122)

The row of a call evaluates the arguments and then passes them, or, for an
operation the row applies itself, goes on with the result. A completed row says
nothing of a stop, so the premise `ArgumentBorrowsPresent` gives the target of
each direct borrow evaluated before it. The walk of the arguments then stops
only at an undefined act of the edge (`arguments_stuck`), also after the target
of an update was taken (`update_stops`). What follows the arguments stops for no
operation, except in the target of an assignment, which `InPlaceTargetsReach`
covers. `call_stops` joins the forms at a statement and at a stage of a result
list.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments CallPoints CallShape

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {dc : DeclaredCall (R.setting src)} {why : String}

/-! ## The targets of the direct borrows -/

/-- Presence speaks of the walk alone, so it holds for a row that need not have
the arrival's store. -/
theorem present_mode (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) {names : List (String × String)} {n : Nat} {E : Prop} (ts : List Tree) :
    ∀ {t : Store}, OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
        (R.params src) (R.source src) names n ts t →
      OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes E)
        (R.params src) (R.source src) names n ts t := by
  induction ts with
  | nil => exact fun _ => trivial
  | cons a ts ih => exact fun h => ⟨h.1, fun t events x walk => ih (h.2 t events x walk)⟩

theorem site_present (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) {names : List (String × String)} {n : Nat} {ts : List Tree}
    {k : List Held → Row SourcePt} {t u : Store} {acc : List RowEvent}
    (site : ArgumentSite R src m s f strand names n ts k u acc)
    (stores : t = u ∨ ∃ q, DescribeProof.Took q acc ∧ SameOff q t u) (E : Prop) :
    OperandsPresent (rowWalking H.runs H.tries site.ready site.found (H.straight site.ready site.found)
      H.writes E) (R.params src) (R.source src) names n ts t :=
  present_mode H site.ready site.found ts
    (FormsProof.site_operands_present borrows H.base H.free H.so described site (H.straight site.ready site.found)
      H.writes stores)

/-! ## The arguments -/

/-- A row that starts with the arguments and stops for an operation stops at an
undefined act of the edge, or after the arguments. -/
theorem arguments_stuck (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reading : (tree, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (typed : ∀ n ∈ dc.args.map (·.2), n.prod = "atom" ∧ (f.point.pos, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ dc.args.map (·.2), RowOrigin R src f fn rd f.point.pos written n)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    {stmt : Tree} {fuel' : Nat}
    (stmtRead : statementRead (R.params src) (R.source src) fn f.point = some (stmt, rd.names, fuel'))
    (phase : ArgumentPhase R src fn f.point stmt m.store (dc.args.map (·.2)) m.store [])
    {fin : List (String × Held) → Row SourcePt}
    (row : Code.rowAt (R.code src) f.point f.act =
      withArgs (R.params src) (R.source src) f.readAct rd.names fuel' dc.args fin)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) :
    R.SiteReached src ∨ ∃ u own args,
      Walks (Q := SourcePt) strand.reach m.store
        (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' dc.args) (.gives u own args) ∧
      execRow strand.reach (fin args) u own = .stuck why := by
  have ordinary : (R.code src).preparationNames f.point = none := by
    cases role : (R.code src).preparationNames f.point with
    | none => rfl
    | some names =>
      rw [DescribeProof.preparation_row role] at ran
      exact ((FormsProof.prepares_refs f.point _ names strand.reach m.store).2 why ran owner).elim
  have stop : execRow strand.reach
      (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' dc.args fin) m.store [] = .stuck why := by
    rw [← row]
    exact ran
  have argumentSite : ArgumentSite R src m s f strand rd.names fuel' (dc.args.map (·.2))
      (fun hs => fin ((dc.args.map (·.1)).zip hs)) m.store [] :=
    ⟨ready, found, ⟨fn, stmt, fn_, stmtRead, phase⟩, by rw [row]; exact .entry, why, stop, owner⟩
  have present := site_present borrows H described argumentSite (.inl rfl) True
  apply Classical.byContradiction
  intro no
  obtain ⟨apart, unpassed⟩ := not_or.1 no
  obtain ⟨ps, made, rfl, _, _⟩ := info_made read
  have edge : FormsProof.OnEdge R src f st (ps.flatMap (·.2.1)) :=
    ⟨[], by simpa using EntryRows.listed_transfer H.base.reads listed state⟩
  have given := H.for_reading (s := s) fn_ reading
    (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes True)
    ready (fun e => e) (fun stands => RowAt.valid stands) (fun no => absurd trivial no)
  refine apart ((arguments_done (Post := fun _ _ _ => True) ordinary rfl given
    (fun n => (operands_taken H.places H.forms H.entries H.selections given n).2) (made.parts fun _ _ _ h => h) typed origins
    (H.begin_walk state stands) edge row present fun b out own args done =>
      ⟨fun _ _ _ _ => trivial, fun _ _ _ => ?_⟩).2 why ran owner)
  have passed : execRow strand.reach
      (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' dc.args fin) m.store [] =
        execRow strand.reach (fin args) b.store ([] ++ own) := done.walk fin []
  exact (unpassed ⟨b.store, own, args, done.walk, passed.symm.trans stop⟩).elim

/-! ## An update -/

/-- The read of a place names a path the walk of the place gives. -/
theorem reading_names {σ : StateSetting} {q : PlaceAt} {name : String} {act : Act σ} (h : q.reading name = some act) :
    ∃ path ∈ q.paths, act.place? = some path := by
  cases root : q.root with
  | some r =>
    simp only [PlaceAt.reading, root, Option.some.injEq] at h
    subst h
    exact ⟨⟨.root r, q.path⟩, by simp [PlaceAt.paths, root], rfl⟩
  | none =>
    cases through : q.through with
    | none => simp [PlaceAt.reading, root, through] at h
    | some ref =>
      simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨⟨.through ref, q.path⟩, by simp [PlaceAt.paths, through], rfl⟩

/-- The edge of an update begins with the acts of its target and their read. -/
theorem update_first {σ : StateSetting} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String}
    {place a : Tree} {others : List (String × Tree)} {nm : String → String} {result site ver : String}
    {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ} (args : dc.args = (param, a) :: others)
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) :
    ∃ as q take more, placeActs rd (nm s!"argument {param}") fuel place = some (as, q) ∧
      q.reading (σ := σ) (nm s!"argument {param}") = some take ∧ acts = as ++ take :: more := by
  obtain ⟨as, q, take, placed, read, call⟩ := update_read h
  obtain ⟨ps, made, actsEq, _, _⟩ := info_made call
  rw [args] at made
  cases made with
  | cons found first rest =>
    simp only [updated, BEq.rfl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at first
    obtain ⟨more, split⟩ : ∃ more, acts = (as ++ [take]) ++ more := by
      rw [actsEq, List.flatMap_cons, first.1]
      exact ⟨_, rfl⟩
    exact ⟨as, q, take, more, placed, read, split.trans (List.append_assoc _ _ _)⟩

/-- The row of an update that stops for an operation stops in finding its target,
or in an argument after the target was read or taken. -/
theorem update_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) {param : String} {place : Tree} {moves : Bool}
    {others : List (String × Tree)} (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {a : Tree} (args : dc.args = (param, a) :: others)
    {nm : String → String} {result site ver : String} {put : Act (R.setting src)}
    (read : updateActs rd fuel dc param place nm result site ver = some (before, info, put))
    (names : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y)
    (is : place.prod = "place") (typed : (f.point.pos, written (placeExpr place)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written place)
    (rest : ∀ n ∈ others.map (·.2), n.prod = "atom" ∧ (f.point.pos, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ others.map (·.2), RowOrigin R src f fn rd f.point.pos written n)
    {fuel' : Nat} (stmtRead : statementRead (R.params src) (R.source src) fn f.point = some (tree, rd.names, fuel'))
    (phase : ∀ t acc, ArgumentPhase R src fn f.point tree m.store (others.map (·.2)) t acc)
    {fin : Place → Held → List (String × Held) → Row SourcePt}
    (row : Code.rowAt (R.code src) f.point f.act =
      takeUpdated (R.params src) (R.source src) f.readAct rd.names fuel' place moves fun q y =>
        withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others (fin q y))
    (passes : ∀ q y xs t acc, execRow strand.reach (fin q y xs) t acc = .stuck why → R.SiteReached src)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  have ordinary : (R.code src).preparationNames f.point = none := by
    cases role : (R.code src).preparationNames f.point with
    | none => rfl
    | some names =>
      rw [DescribeProof.preparation_row role] at ran
      exact ((FormsProof.prepares_refs f.point _ names strand.reach m.store).2 why ran owner).elim
  have along := H.begin_walk state stands
  have transfer := EntryRows.listed_transfer H.base.reads listed state
  have placed : ∀ {acts}, EdgeOf R src m prior s f acts st (R.reading src m prior s f) inputs →
      NamesPlaced rd.names f.readAct st (R.reading src m prior s f) inputs := fun edge _ _ _ x r scope =>
    FormsProof.reading_place (edge.on.named H.base.accepts H.base.reads H.base.laws at_.found at_.listed scope).2
  have atRow : RowAt R src m s f strand True (takeUpdated (R.params src) (R.source src) f.readAct rd.names
      fuel' place moves fun q y => withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others (fin q y))
      [] st (R.reading src m prior s f) := by
    rw [← row]
    exact ⟨⟨m.store, .entry, FormsProof.keepsComplete_refl _, fun _ => rfl⟩,
      (FormsProof.Stood.start (R := R) (src := src) (m := m) (s := s) (f := f) (st0 := st) (strand := strand)
        (prior := prior) H.base.validity).valid.validWith, ordinary⟩
  have stop := ran
  rw [row] at stop
  cases measured : measured? (R.params src) (R.source src) place with
  | some how =>
    obtain ⟨as, q, take, more, acts, reads, rfl⟩ := update_first args read
    have on : FormsProof.OnEdge R src f st (as ++ take :: more) := ⟨[], by simpa using transfer⟩
    have edge : EdgeOf R src m prior s f (as ++ take :: more) st (R.reading src m prior s f) inputs :=
      ⟨⟨st, _, [], [], inputs, by simpa using transfer, rfl, .point _ _ state stands.standing, .nil _ _ _⟩,
        fun _ _ _ _ => .inl rfl⟩
    have given := H.operands ready found at_
    have here := (operands_taken H.places H.forms H.entries H.selections given fuel').1.places fuel' (Nat.le_refl _) place is (.inl typed) origin
      fuel _ as q acts (take :: more) st _ inputs [] _ edge (placed edge) atRow
    cases here with
    | gives events x _ b _ walk _ _ _ _ _ =>
      have done : execRow strand.reach
          (withPlace (R.params src) (R.source src) f.readAct rd.names fuel' place fun _ => .finish (.ret [])) m.store [] =
            .ok b.store ([] ++ events) (.ret []) := walk (fun _ => .finish (.ret [])) []
      exact False.elim (own_execRow_finishes strand.reach
        (measured_stops H.base.reads.places.measures (by rw [measured]; exact Option.some_ne_none _) _) done)
    | stops why' walk undefined =>
      have walk : Walks (Q := SourcePt) strand.reach m.store
          (withPlace (R.params src) (R.source src) f.readAct rd.names fuel' place) (.stops why') := walk
      rw [takeUpdated] at stop
      have same : why' = why := RowResult.stuck.inj ((walk _ []).symm.trans stop)
      obtain ⟨path, there, uses⟩ := reading_names reads
      exact (FormsProof.walked along (Formed.place_rootless acts) (on.before (ys := take :: more))
        (fun _ => ⟨take, path, there, uses, by
          have on' : FormsProof.OnEdge R src f st ((as ++ [take]) ++ more) := by
            rw [List.append_assoc]
            exact on
          exact on'.before⟩) undefined).2 why (by rw [same]) owner
  | none =>
    obtain ⟨_, head, ps, _, rfl, _, _, one, more⟩ :=
      update_parts args read names (EntryRows.listed_formed H.base.accepts listed state) is
        (by rw [at_measure at_, measured])
    rw [List.flatMap_cons] at transfer
    have on : FormsProof.OnEdge R src f st (head.2.1 ++ ps.flatMap (·.2.1)) := ⟨[], by simpa using transfer⟩
    have edge : EdgeOf R src m prior s f (head.2.1 ++ ps.flatMap (·.2.1)) st (R.reading src m prior s f) inputs :=
      ⟨⟨st, _, [], [], inputs, by simpa using transfer, rfl, .point _ _ state stands.standing, .nil _ _ _⟩,
        fun _ _ _ _ => .inl rfl⟩
    have quiet := Formed.atom_rootless (x := head.2.2.1) one
    have given := H.for_walk (s := s) at_
      (takingWalk H.runs H.tries ready found (H.straight ready found) H.writes)
      ready (fun e => e) (fun stands => stands.valid) (fun no => absurd trivial no)
    rcases target_read (fun n => (operands_taken H.places H.forms H.entries H.selections given n).1) (fuel := fuel') is measured typed origin one
        edge (placed edge)
        (enter := fun q y => withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others (fin q y))
        (moves := moves) atRow with
      ⟨why', halts, undefined⟩ | ⟨acc, q, y, t, b, out, first, _, path, off, next⟩
    · rw [takeUpdated] at stop
      have same : why' = why := RowResult.stuck.inj ((halts _ []).symm.trans stop)
      exact (FormsProof.walked along quiet on.before (fun ne => absurd rfl ne) undefined).2 why (by rw [same]) owner
    · have stuck := (CutRow.path_runs path).symm.trans ran
      have replay : execRow strand.reach
          (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others (fin q y)) b.store acc =
            .stuck why := by
        rcases off with eq | ⟨took, same⟩
        · rw [eq]
          exact stuck
        · have both := row_same_off (takes_apart H.runs H.tries ready found q) _ path took same
          rw [stuck] at both
          exact both owner
      have argumentSite : ArgumentSite R src m s f strand rd.names fuel' (others.map (·.2))
          (fun hs => fin q y ((others.map (·.1)).zip hs)) t acc :=
        ⟨ready, found, ⟨fn, tree, at_.found, stmtRead, phase t acc⟩, path, why, stuck, owner⟩
      have present := site_present borrows H described argumentSite (off.imp id fun h => ⟨q, h⟩) False
      have given := H.for_walk (s := s) at_
        (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
        ready (fun e => e) (fun stands => RowAt.valid stands)
        (fun _ {_ _ _} stands => by
          obtain ⟨u, path, _⟩ := RowAt.stands stands
          exact H.whole s f strand ready found u _ path)
      have walked := arguments_evaluated given (fun n => (operands_taken H.places H.forms H.entries H.selections given n).2)
        (later := []) (fuel := fuel') (k := fin q y) (st := st.applyAll head.2.1) (b := b)
        (held := out) (acc := acc) more rest origins (by rw [List.append_nil]; exact edge.after quiet first)
        ((placed edge).after first quiet) next present
      cases walked with
      | stops why' walk undefined =>
        have walk : Walks (Q := SourcePt) strand.reach b.store
            (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others) (.stops why') := walk
        have same : why' = why := RowResult.stuck.inj ((walk (fin q y) acc).symm.trans replay)
        have tail : Formed.Rootless (ps.flatMap (·.2.1)) := by
          have h := more.rootless
          rw [List.flatMap_map] at h
          exact h
        have farther := along.step (acts := head.2.1) first (FormsProof.places_stay first quiet)
        exact (FormsProof.walked farther tail on (fun ne => absurd rfl ne) undefined).2 why (by rw [same]) owner
      | gives events xs _ b' _ walk _ _ _ _ _ =>
        have walk : Walks (Q := SourcePt) strand.reach b.store
            (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others) (.gives b'.store events xs) := walk
        exact passes q y xs _ _ ((walk (fin q y) acc).symm.trans replay)

/-! ## An operation the row applies -/

/-- What `resolveCall` finds to be an operation, the parameters resolve from the
path the callee's node spells. -/
theorem operation_path {prm : RowParams} {source : Source} {call : Tree} {op : String}
    (h : resolveCall prm source call = .operation op) : ∃ path, prm.callee source path = .operation op := by
  unfold resolveCall at h
  split at h
  · exact ⟨_, h⟩
  · cases h

/-- The operands of a declared operation each had a value, whose operation is
total, so the row stops at an undefined act or after the result. -/
theorem operation_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (mem : fn ∈ (R.source src).fns)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reading : (tree, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {stmt e : Tree} {fuel' : Nat} {k : Held → Row SourcePt}
    (stmtRead : statementRead (R.params src) (R.source src) fn f.point = some (stmt, rd.names, fuel'))
    (first : (rowExprs stmt).head? = some e) (inside : (f.point.pos, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc)
    (runs : dc.endsRow = false) {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall (R.params src) (R.source src) (.node "call" ck) = .operation dc.callee)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (phase : ArgumentPhase R src fn f.point stmt m.store ((callArgs ck).map (·.2)) m.store [])
    (full : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct rd.names fuel' e k)
    (rest : ∀ r u own, Walks (Q := SourcePt) strand.reach m.store
        (withExpr (R.params src) (R.source src) f.readAct rd.names fuel' e) (.gives u own (.owned r)) →
      execRow strand.reach (k (.owned r)) u own = .stuck why → R.SiteReached src)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  obtain ⟨_, _, operands, _⟩ := H.base.reads.rows.inPlace fn mem f.point stmt rd.names fuel' e dc ck
    stmtRead first declared runs kids
  have argRow := full.trans (operation_arguments kids resolved operands _ _ _ k)
  have typed := call_typed H.base.reads mem reading kids inside
  have origins := call_origins origin kids
  rw [← operands.operands] at typed origins phase
  rcases arguments_stuck borrows H described ready found fn_ reading state stands listed typed origins read stmtRead phase
    argRow ran owner with reached | ⟨u, own, args, walk, stop⟩
  · exact reached
  · unfold operated at stop
    split at stop
    case h_2 =>
      have same := RowResult.stuck.inj stop
      rw [← same] at owner
      exact absurd owner (by decide +kernel)
    rename_i ws owned
    unfold fromResult at stop
    split at stop
    case h_2 =>
      rename_i why' failed
      have same : why' = why := RowResult.stuck.inj stop
      obtain ⟨path, at_⟩ := operation_path resolved
      rw [← same] at owner
      exact absurd owner (H.base.reads.total path dc.callee at_
        (by rw [CallEdges.declared_of declared]; rfl) _ _ _ failed)
    rename_i r resultEq
    refine rest r u own (fun next acc => ?_) stop
    have walk : ∀ fin acc, execRow strand.reach (withArgs (R.params src) (R.source src) f.readAct rd.names fuel'
        dc.args fin) m.store acc = execRow strand.reach (fin args) u (acc ++ own) := walk
    rw [operation_arguments kids resolved operands, walk _ acc]
    simp only [operated, owned, resultEq, fromResult]

/-! ## The rows of a statement -/

theorem callRow_ends {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)} {n : Nat}
    {g : SourceFn} {as : List (String × Tree)} {dests : List Place} {resume : Option SourcePt} :
    ∃ fin, callRow (fun q _ => q) prm source act names n g as dests resume = withArgs prm source act names n as fin ∧
      ∀ args, Rests (fin args) := by
  refine ⟨_, rfl, fun args => ?_⟩
  cases resume with
  | none => exact rests_outside FormsProof.normalExit_apart
  | some q => exact rests_finish

section Statement

variable {e : Tree}

/-- Where the source reads the arguments of a call at a statement. -/
theorem at_phase (at_ : At R src f.point fn tree rd fuel written) {ts : List Tree} {t : Store} {acc : List RowEvent}
    (source : ArgumentSource R src fn f.point.fn tree m.store ts t acc) :
    ArgumentPhase R src fn f.point tree m.store ts t acc := by
  obtain ⟨pi, pos, stage⟩ := at_.unlisted
  refine ⟨pi, pos, ?_⟩
  rw [stage]
  exact ⟨at_.phase.imp_right .inl, source⟩

private theorem update_names {σ : StateSetting} {sp : SourceStateParams σ} {caller : String}
    {expr : Tree} {params rest : List (String × Tree)} {x : String} {a : Tree}
    (same : params = sp.judgedArgs caller expr ((x, a) :: rest)) :
    ∃ name others, params = (name, a) :: others ∧ others.map Prod.snd = rest.map Prod.snd := by
  obtain ⟨name, others, head, _⟩ := judgedArgs_cons (sp := sp) (caller := caller) (e := expr) x a rest
  have values := judgedArgs_operands (sp := sp) (caller := caller) (e := expr) ((x, a) :: rest)
  rw [head, List.map_cons, List.map_cons] at values
  exact ⟨name, others, same.trans head, (List.cons.inj values).2⟩

theorem entered_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (alone : (R.code src).siteAt f.point = none)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (call : RowCall tree e) {g : SourceFn} {as : List (String × Tree)}
    (is : callOf (R.params src) (R.source src) e = some (g, as)) (same : dc.args.map Prod.snd = as.map Prod.snd)
    (plain : tree.prod = "set_stmt" → updateOf (R.params src) (R.source src) tree = none)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  obtain ⟨_, ck, kids, sub⟩ := callOf_args is
  rw [← same] at sub
  have typed := call_typed H.base.reads at_.mem at_.listed kids (at_.inside e ck call kids)
  have origins := call_origins ((at_.origin _ ck call kids).origin (f := f) at_.listed) kids
  obtain ⟨pi, stEq, sc, stmtRead, row⟩ := row_stmt H ready found at_ alone
  subst tree
  rcases stmtRow_calls (mk := fun q _ => q) (info := posInfo) (name := fn.name) (pos := f.point.pos)
    (caller := none) (act := f.readAct) (f := fn) at_.one call is plain with ⟨dests, resume, eq⟩ | ⟨why', eq, apart⟩
  · obtain ⟨fin, walk, rests⟩ := callRow_ends (prm := R.params src) (source := R.source src) (act := f.readAct)
      (names := pi.scope) (n := pi.fuel) (g := g) (as := as) (dests := dests) (resume := resume)
    have full := row.trans (eq.trans walk)
    rw [sc, withArgs_ordinal same] at full
    rcases arguments_stuck borrows H described ready found at_.found at_.listed state stands listed
      (fun n hn => typed n (sub n hn)) (fun n hn => origins n (sub n hn)) read stmtRead (by rw [same]; exact at_phase at_ (.call call (.body is))) full ran owner with
      reached | ⟨_, _, args, _, stop⟩
    · exact reached
    · exact absurd owner ((rests _).apart stop)
  · rw [row, eq] at ran
    have same : why' = why := RowResult.stuck.inj ran
    exact absurd owner (same ▸ apart)

/-- A row that is the walk of an instance's operands, at a statement or at a
stage of a result list. -/
theorem instance_row_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (mem : fn ∈ (R.source src).fns)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reading : (tree, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (inside : (f.point.pos, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    {t : CallTarget} {ts : List Tree}
    (inst : instanceOf? (R.params src) (R.source src) fn.name none e = some (t, ts))
    (count : ts.length = t.params.length)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    {stmt : Tree} {fuel' : Nat}
    (stmtRead : statementRead (R.params src) (R.source src) fn f.point = some (stmt, rd.names, fuel'))
    (phase : ArgumentPhase R src fn f.point stmt m.store ts m.store []) {dest : Place} {resume : Option SourcePt}
    (row : Code.rowAt (R.code src) f.point f.act =
      targetRow (fun q _ => q) (R.params src) (R.source src) f.readAct rd.names fuel' t ts dest resume)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  have same : dc.args.map Prod.snd = ((t.params.map Prod.fst).zip ts).map Prod.snd := by
    rw [declared_instance_args declared inst, judgedArgs_operands]
  have values : dc.args.map Prod.snd = ts := same.trans (List.map_snd_zip (by simp [count]))
  obtain ⟨ck, _, kids, _⟩ := instance_shape inst
  have typed := call_typed H.base.reads mem reading kids inside
  have origins := call_origins origin kids
  rw [← instance_values kids inst, ← values] at typed origins
  have full := row.trans (target_walk count)
  rw [withArgs_ordinal same] at full
  rcases arguments_stuck borrows H described ready found fn_ reading state stands listed typed origins read stmtRead
    (by rw [values]; exact phase) full ran owner with reached | ⟨u, own, args, _, stop⟩
  · exact reached
  · exact (finish_target (R := R) (src := src) t dest resume _ u own).2 why stop owner

theorem instance_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (alone : (R.code src).siteAt f.point = none)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (call : RowCall tree e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    {t : CallTarget} {ts : List Tree}
    (inst : instanceOf? (R.params src) (R.source src) fn.name none e = some (t, ts))
    (plain : tree.prod = "set_stmt" → targetUpdateOf? (R.params src) (R.source src) fn.name tree = none)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  have count := at_.arity (.inl ⟨rfl, call⟩) inst
  obtain ⟨ck, _, kids, _⟩ := instance_shape inst
  have phase : ArgumentPhase R src fn f.point tree m.store ts m.store [] := at_phase at_ (.call call (by
    rw [at_.name]
    exact .target (instance_call inst) inst))
  obtain ⟨pi, stEq, sc, stmtRead, row⟩ := row_stmt H ready found at_ alone
  subst tree
  rcases stmtRow_calls_target (mk := fun q _ => q) (info := posInfo) (pos := f.point.pos)
    (caller := none) (act := f.readAct) (f := fn) at_.one call inst plain with ⟨dest, resume, eq⟩ | ⟨why', eq, apart⟩
  · exact instance_row_stops borrows H described ready found at_.mem at_.found at_.listed state stands listed
      (at_.inside e ck call kids) ((at_.origin e ck call kids).origin at_.listed) declared inst count read stmtRead phase (row.trans (eq.trans (by rw [sc]))) ran owner
  · rw [row, eq] at ran
    have same : why' = why := RowResult.stuck.inj ran
    exact absurd owner (same ▸ apart)

/-- An update by a function of the source. -/
theorem updated_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (alone : (R.code src).siteAt f.point = none)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (call : RowCall tree e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (kind : tree.prod = "set_stmt") {u : UpdateCall} (update : updateOf (R.params src) (R.source src) tree = some u)
    {nm : String → String} {result site ver : String} {put : Act (R.setting src)}
    (read : updateActs rd fuel dc (dc.firstParam u.param) u.place nm result site ver = some (before, info, put))
    (names : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  obtain ⟨e', a, expr, is, updated⟩ := updateOf_call update
  obtain rfl := EntryCalls.rowCall_same at_.one call (.assigned kind expr)
  obtain ⟨_, ck, kids, sub⟩ := callOf_args is
  have typed := call_typed H.base.reads at_.mem at_.listed kids (at_.inside _ ck call kids)
  have origins := call_origins ((at_.origin _ ck call kids).origin (f := f) at_.listed) kids
  have same := declared_source_args declared is
  obtain ⟨param, others, args, values⟩ := update_names same
  rw [show dc.firstParam u.param = param by unfold DeclaredCall.firstParam; rw [args]; rfl] at read
  obtain ⟨_, _, _, placed, _⟩ := update_read read
  obtain ⟨place, source⟩ := target_typed H.base.reads at_ kind update expr kids is updated
    (typed a (sub a List.mem_cons_self)) placed
  have phase : ∀ t acc, ArgumentPhase R src fn f.point tree m.store (u.rest.map (·.2)) t acc := fun _ _ =>
    at_phase at_ (.update kind update)
  obtain ⟨pi, stEq, sc, stmtRead, row⟩ := row_stmt H ready found at_ alone
  subst tree
  obtain ⟨resume, eq⟩ := stmtRow_updates (mk := fun q _ => q) (info := posInfo)
    (name := fn.name) (pos := f.point.pos) (caller := none) (act := f.readAct) (f := fn) kind update
  rw [eq, sc, updateRow_enters, update_ordinal values] at row
  rw [← values] at phase
  refine update_stops borrows H described ready found at_ state stands listed args read names place source
    ((origins a (sub a List.mem_cons_self)).kid (updated_kid updated))
    (fun n hn => typed n (sub n (List.mem_cons_of_mem _ (by rw [← values]; exact hn))))
    (fun n hn => origins n (sub n (List.mem_cons_of_mem _ (by rw [← values]; exact hn)))) stmtRead phase row
    (fun q y xs t acc stop => ?_) ran owner
  cases resume with
  | none =>
    have same : whyNormalExit = why := RowResult.stuck.inj stop
    exact absurd owner (same ▸ FormsProof.normalExit_apart)
  | some next => cases stop

/-- An update by an instance. -/
theorem instance_update_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (alone : (R.code src).siteAt f.point = none)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (call : RowCall tree e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (kind : tree.prod = "set_stmt") {u : TargetUpdate}
    (none_ : updateOf (R.params src) (R.source src) tree = none)
    (update : targetUpdateOf? (R.params src) (R.source src) fn.name tree = some u) {param : String}
    (first : u.target.params.head?.map (·.1) = some param)
    {nm : String → String} {result site ver : String} {put : Act (R.setting src)}
    (read : updateActs rd fuel dc (dc.firstParam param) u.place nm result site ver = some (before, info, put))
    (names : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  obtain ⟨e', a, expr, inst, updated, test⟩ := target_update update
  obtain rfl := EntryCalls.rowCall_same at_.one call (.assigned kind expr)
  have count := at_.arity (.inl ⟨rfl, call⟩) inst
  have same := declared_instance_args declared inst
  obtain ⟨p, ps, head⟩ := List.exists_cons_of_ne_nil (show u.target.params ≠ [] from by
    intro empty
    rw [empty] at first
    cases first)
  rw [head, List.map_cons, List.zip_cons_cons] at same
  obtain ⟨formal, others, args, ordered⟩ := update_names same
  have size : u.rest.length = (ps.map Prod.fst).length := by
    rw [head, List.length_cons, List.length_cons] at count
    rw [List.length_map]
    exact Nat.succ.inj count
  have actual : ((ps.map Prod.fst).zip u.rest).map Prod.snd = u.rest := List.map_snd_zip (Nat.le_of_eq size)
  have values := ordered.trans actual
  have params : p.1 :: (((ps.map Prod.fst).zip u.rest).map Prod.fst) = u.target.params.map Prod.fst := by
    rw [List.map_fst_zip (Nat.le_of_eq size.symm), head, List.map_cons]
  obtain ⟨ck, _, kids, _⟩ := instance_shape inst
  have trees := instance_values kids inst
  have typed := call_typed H.base.reads at_.mem at_.listed kids (at_.inside _ ck call kids)
  have origins := call_origins ((at_.origin _ ck call kids).origin (f := f) at_.listed) kids
  rw [← trees] at typed origins
  rw [show dc.firstParam param = formal by unfold DeclaredCall.firstParam; rw [args]; rfl] at read
  obtain ⟨_, _, _, placed, _⟩ := update_read read
  obtain ⟨isPlace, node⟩ := first_typed H.base.reads at_ kind test expr kids (fun label b more head => by
    rw [head, List.map_cons] at trees
    exact (List.cons.inj trees).1) updated (typed a List.mem_cons_self) placed
  have phase : ∀ t acc, ArgumentPhase R src fn f.point tree m.store (others.map (·.2)) t acc := fun _ _ => by
    rw [values]
    exact at_phase at_ (.targetUpdate kind (by rw [at_.name]; exact update))
  obtain ⟨pi, stEq, sc, stmtRead, row⟩ := row_stmt H ready found at_ alone
  subst tree
  obtain ⟨resume, eq⟩ := stmtRow_updates_target (mk := fun q _ => q) (info := posInfo)
    (name := fn.name) (pos := f.point.pos) (caller := none) (act := f.readAct) (f := fn) kind none_ update
  rw [eq, sc, targetUpdateRow_walk actual params, update_ordinal ordered] at row
  exact update_stops borrows H described ready found at_ state stands listed args read names
    isPlace node ((origins a List.mem_cons_self).kid (updated_kid updated))
    (fun n hn => typed n (List.mem_cons_of_mem _ (by rw [← values]; exact hn)))
    (fun n hn => origins n (List.mem_cons_of_mem _ (by rw [← values]; exact hn))) stmtRead phase row
    (fun q y xs t acc stop => (finish_target (R := R) (src := src) u.target q resume _ t acc).2 why stop owner) ran owner

/-- An operation applied at a statement. -/
theorem applied_stops (borrows : ArgumentBorrowsPresent) (targets : InPlaceTargetsReach R src env start m prior)
    (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f) (source : R.InSource src f.point)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (alone : (R.code src).siteAt f.point = none)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (call : RowCall tree e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc)
    {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall (R.params src) (R.source src) (.node "call" ck) = .operation dc.callee)
    (applies : dc.applies = some (rowKeyOf dc.callee (callTargs ck)))
    (stays : tree.prod ≠ "return_stmt") (settles : propagated? tree = none)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  have runs : dc.endsRow = false := by simp [DeclaredCall.endsRow, applies]
  have phase : ArgumentPhase R src fn f.point tree m.store ((callArgs ck).map (·.2)) m.store [] :=
    at_phase at_ (.call call (.operation kids resolved declared applies))
  obtain ⟨pi, stEq, scope, stmtRead, row⟩ := row_stmt H ready found at_ alone
  subst tree
  rcases stmtRow_operates_rests (mk := fun q _ => q) (info := posInfo) (name := fn.name) (pos := f.point.pos)
    (caller := none) (act := f.readAct) (f := fn) at_.one call kids resolved stays settles with
    ⟨k, expr, rests⟩ | ⟨why', eq, apart⟩
  · have first := first_expression at_.one call (by
      intro kind
      have out : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo { fn := fn.name, pos := f.point.pos }
          f.readAct fn pi = .outside "no row at this point" := by
        simp only [stmtRow, Formed.early0, kind, ↓reduceIte]
        rfl
      rw [row, out] at ran
      have same : "no row at this point" = why := RowResult.stuck.inj ran
      rw [← same] at owner
      exact absurd owner (by decide +kernel))
    rw [scope] at expr
    refine operation_stops borrows H described ready found at_.mem at_.found at_.listed state stands listed stmtRead
      first (at_.inside e ck call kids) ((at_.origin e ck call kids).origin at_.listed) declared runs kids resolved read phase (row.trans expr)
      (fun r u own walk stop => ?_) ran owner
    by_cases kind : pi.stmt.prod = "set_stmt"
    · exact targets described s f strand fn pi.stmt rd.names pi.fuel dc.callee (callTargs ck) u own r why ready source
        found at_.found stmtRead kind
        ⟨strand, fn, pi.stmt, rd.names, pi.fuel, e, k, found, at_.found, stmtRead, first,
          ⟨dc, declared, runs, rfl, ck, kids, rfl⟩, row.trans expr, walk⟩ ran owner
    · exact absurd owner ((rests kind _).apart stop)
  · rw [row, eq] at ran
    have same : why' = why := RowResult.stuck.inj ran
    exact absurd owner (same ▸ apart)

end Statement

/-! ## A self-tail transfer -/

theorem transfer_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) {e : Tree}
    (call : Transfer R src f.point fn tree rd fuel written e dc before info)
    (alone : (R.code src).siteAt f.point = none)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  obtain ⟨_, _, order, actual⟩ := CallEdges.declared_tail call.made
  obtain ⟨ck, kids, operands⟩ := transfer_operands actual
  have typed := call_typed H.base.reads call.mem call.listed kids
    (transfer_inside H.base.reads call.found call.phase call.kind call.sole call.mem (fun _ => call.stands) kids)
  have origins := call_origins ((call.origin ck kids).origin (f := f) call.listed) kids
  rw [← operands] at typed origins
  obtain ⟨nm, result, site, read⟩ := call.args
  have source : ArgumentSource R src fn f.point.fn tree m.store (dc.args.map (·.2)) m.store [] :=
    .tail (.returned call.kind call.sole) call.kind actual
  have phase : ArgumentPhase R src fn f.point tree m.store (dc.args.map (·.2)) m.store [] := by
    rcases call.phase with ⟨at_, _⟩ | ⟨joined, pi, _, pos, stage, _⟩
    · exact at_phase at_ source
    · refine ⟨pi, pos, ?_⟩
      rw [stage]
      exact ⟨.inr (.inr joined), source⟩
  obtain ⟨pt, fuel', stmtRead, row⟩ :=
    transfer_row H ready found call.found call.phase call.kind call.sole actual call.outside alone
  rw [transfer_walk order] at row
  rcases arguments_stuck borrows H described ready found call.found call.listed state stands listed typed origins read
    stmtRead phase row ran owner with reached | ⟨u, own, args, _, stop⟩
  · exact reached
  · exact (finish_transfer (R := R) (src := src) fn _ args u own).2 why stop owner

/-! ## A stage of a result list -/

theorem stage_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (mem : fn ∈ (R.source src).fns) {e : Tree}
    (call : StageCall R src f.point fn rd fuel written e dc before info)
    (alone : (R.code src).siteAt f.point = none)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  obtain ⟨pi, es, i, second, stmt, next, pos, stage, item, stmtRead, first, rows⟩ := call.row
  obtain ⟨whole, shape⟩ := rows f.readAct
  have row := (stage_at H ready found call.found call.phase alone).trans whole
  obtain ⟨tree, reading, source⟩ := call.reading
  have origin := source.origin (f := f) reading
  obtain ⟨nm, result, site, args⟩ := call.args
  have declared := call.declared
  have here : ∀ {ts}, ArgumentCall (R.params src) (R.stateParams src) (R.source src) f.point.fn e ts →
      ArgumentPhase R src fn f.point stmt m.store ts m.store [] := by
    intro ts called
    refine ⟨pi, pos, ?_⟩
    rw [stage]
    exact ⟨rfl, rfl, e, item, called⟩
  rcases declared_cases declared with ⟨g, as, d, called, _, eq⟩ | ⟨t, ts, _, none_, inst, _, _⟩ |
      ⟨ck, op, d, as, none_, inst, kids, _, resolved, operationDecl, eq⟩
  · have same : dc.args.map Prod.snd = as.map Prod.snd := by
      rw [declared_source_args declared called, judgedArgs_operands]
    obtain ⟨_, ck, kids, sub⟩ := callOf_args called
    rw [← same] at sub
    have typed := call_typed H.base.reads mem reading kids call.inside
    obtain ⟨fin, walk, rests⟩ := callRow_ends (prm := R.params src) (source := R.source src) (act := f.readAct)
      (names := rd.names) (n := pi.fuel) (g := g) (as := as) (dests := [listSlot f.readAct i]) (resume := some next)
    have full : Code.rowAt (R.code src) f.point f.act =
        withArgs (R.params src) (R.source src) f.readAct rd.names pi.fuel as fin := by
      rw [row, shape, ← walk]
      simp only [stageRow, called]
    rw [withArgs_ordinal same] at full
    rcases arguments_stuck borrows H described ready found call.found reading state stands listed
      (fun n hn => typed n (sub n hn)) (fun n hn => call_origins origin kids n (sub n hn))
      args stmtRead (by rw [same]; exact here (.body called)) full ran owner with
      reached | ⟨_, _, xs, _, stop⟩
    · exact reached
    · exact absurd owner ((rests _).apart stop)
  · have inst' := inst
    rw [← call.name] at inst'
    have count : ts.length = t.params.length := H.base.reads.instanceArguments call.found pos (by
      unfold InstanceExpression
      rw [stage]
      exact ⟨rfl, item⟩) inst'
    refine instance_row_stops borrows H described ready found mem call.found reading state stands listed call.inside origin
      declared inst count args stmtRead (here (.target none_ inst')) (dest := listSlot f.readAct i)
      (resume := some next) ?_ ran owner
    rw [row, shape]
    simp only [stageRow, none_, inst']
  · have callee : dc.callee = op := by
      rw [eq]
      exact judgedName_direct (H.base.reads.operationsDirect _ _ _ _ kids resolved operationDecl _) _
    have applies : dc.applies = some (rowKeyOf op (callTargs ck)) := by rw [eq]; rfl
    have declared' : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc := by
      rw [call.name]
      exact declared
    have inst' := inst
    rw [← call.name] at inst'
    have obj : objectOf (R.params src) (R.source src) e = none := by simp [objectOf, kids, resolved]
    have full : Code.rowAt (R.code src) f.point f.act = withExpr (R.params src) (R.source src) f.readAct rd.names pi.fuel e
        fun h => .write (listSlot f.readAct i) h (.finish (.goto next)) := by
      rw [row, shape]
      simp only [stageRow, none_, inst', obj]
    have rests : ∀ h, Rests (Q := SourcePt) (.write (listSlot f.readAct i) h (.finish (.goto next))) := fun _ =>
      rests_write rests_finish
    exact operation_stops borrows H described ready found mem call.found reading state stands listed stmtRead first
      call.inside origin declared' (by simp [DeclaredCall.endsRow, applies]) kids (by rw [callee]; exact resolved) args
      (here (.operation kids resolved declared' applies)) full
      (fun r u own _ stop => absurd owner ((rests (.owned r)).apart stop)) ran owner

/-! ## Every call -/

/-- The continuation after an in-place operation depends on the statement.
Body calls, updates and list stages share the same stop proof in both groups. -/
theorem call_stops_with (borrows : ArgumentBorrowsPresent)
    (H : Known w permits src env start received m prior) (described : R.Described src env start (m :: prior))
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (passes : PassesCall (R.symbolic src) (SPt.of f.point)) (away : f.point.phase ≠ 5)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (operation : ∀ {fn tree rd fuel written before info e} {dc : DeclaredCall (R.setting src)}
        {ck nm result site},
      At R src f.point fn tree rd fuel written → (R.code src).siteAt f.point = none →
      (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts →
      RowCall tree e →
      declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc →
      e.kids = [.node "call" ck] →
      resolveCall (R.params src) (R.source src) (.node "call" ck) = .operation dc.callee →
      dc.applies = some (rowKeyOf dc.callee (callTargs ck)) →
      callInfoOf rd fuel dc nm result site = some (before, info) → R.SiteReached src)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  have caller := Others.ready_plain H.runs ready
  cases alone : (R.code src).siteAt f.point with
  | some z =>
    exact ((FormsProof.site_prepares H.runs ready caller alone).2 _ _).2 why ran owner |>.elim
  | none =>
  obtain ⟨q, before, info, after, into⟩ := passes
  have listed := List.mem_append_left (R.symbolic src).starts (EntryRows.into_listed H.base.accepts H.base.reads into)
  rcases CallPoints.call_at H.base.reads caller into with five |
      ⟨fn, mem, ed, stage, acts, called, is, given⟩ | ⟨fn, tree, rd, fuel, written, e, dc, call⟩ |
      ⟨fn, tree, rd, fuel, written, at_, e, dc, call, declared, read⟩
  · exact absurd five away
  · subst acts given
    obtain ⟨rd, fuel, written, e, dc, call⟩ := CallPoints.stage_call H.base.reads caller mem stage is
    exact stage_stops borrows H described ready found mem call alone state stands listed ran owner
  · exact transfer_stops borrows H described ready found call alone state stands listed ran owner
  · rcases read with ⟨plain, nm, result, site, read⟩ | ⟨u, nm, result, site, ver, put, kind, update, read, names⟩
    · rcases declared_cases declared with ⟨g, as, _, is, _, eq⟩ | ⟨t, ts, _, _, inst, _⟩ |
          ⟨ck, op, d, as, _, _, kids, _, resolved, operationDecl, eq⟩
      · exact entered_stops borrows H described ready found at_ alone state stands listed call is
          (by rw [declared_source_args declared is, judgedArgs_operands])
          (fun kind => (not_updated (plain kind)).1) read ran owner
      · refine instance_stops borrows H described ready found at_ alone state stands listed call declared inst
          (fun kind => ?_) read ran owner
        cases target : targetUpdateOf? (R.params src) (R.source src) fn.name tree with
        | none => rfl
        | some u =>
          obtain ⟨e', a, expr, inst', _⟩ := target_update target
          obtain rfl := EntryCalls.rowCall_same at_.one call (.assigned kind expr)
          have count := at_.arity (.inl ⟨rfl, call⟩) inst'
          rw [(not_updated (plain kind)).2 u target] at count
          cases count
      · have callee : dc.callee = op := by
          rw [eq]
          exact judgedName_direct (H.base.reads.operationsDirect _ _ _ _ kids resolved operationDecl _) _
        exact operation at_ alone listed call (by rw [at_.name]; exact declared) kids
          (by rw [callee]; exact resolved) (by rw [callee, eq]; rfl) read
    · cases source_ : updateOf (R.params src) (R.source src) tree with
      | some v =>
        unfold updatedBy? at update
        rw [source_] at update
        obtain rfl := Option.some.inj update
        exact updated_stops borrows H described ready found at_ alone state stands listed call declared kind source_
          read names ran owner
      | none =>
        unfold updatedBy? at update
        rw [source_] at update
        obtain ⟨v, target, update⟩ := Option.bind_eq_some_iff.1 update
        obtain ⟨p, first, rfl⟩ := Option.map_eq_some_iff.1 update
        exact instance_update_stops borrows H described ready found at_ alone state stands listed call declared kind
          source_ target (param := p.1) (by rw [first]; rfl) read names ran owner

/-- The row of a point that passes a call and stops for an operation reached a
site. Where the statement returns or propagates the call's value, the rest of
its row belongs to the group of returns. -/
theorem call_stops (borrows : ArgumentBorrowsPresent) (targets : InPlaceTargetsReach R src env start m prior)
    (H : Known w permits src env start received m prior) (described : R.Described src env start (m :: prior))
    (ready : Ready m s f) (source : R.InSource src f.point) (found : m.strand? s = some strand)
    (passes : PassesCall (R.symbolic src) (SPt.of f.point)) (away : f.point.phase ≠ 5)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (stays : ∀ fn tree rd fuel written, At R src f.point fn tree rd fuel written →
      tree.prod ≠ "return_stmt" ∧ propagated? tree = none)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  refine call_stops_with borrows H described ready found passes away state stands ?_ ran owner
  intro fn tree rd fuel written before info e dc ck nm result site at_ alone listed call declared kids resolved applies read
  obtain ⟨stay, settle⟩ := stays _ _ _ _ _ at_
  exact applied_stops borrows targets H described ready source found at_ alone state stands listed call
    declared kids resolved applies stay settle read ran owner

end Kernel.DescribeProof.CallTaken
