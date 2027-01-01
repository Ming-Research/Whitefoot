module

public import Whitefoot.DescribeProof.Expressions.CallTaken
public import Whitefoot.DescribeProof.Expressions.TakenAsRead
public import Whitefoot.OwnProofs.CutRow

/-!
# The first argument of an update (part L8, #2154)

The acts of an update read the old value of its target even when the row
takes it. Only the first parameter gets that read. Formation gives distinct
parameter names and the edge gives distinct names to their values. The
remaining arguments therefore have the ordinary acts of atoms.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments CallPoints

section Parts

variable {σ : StateSetting} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree}
  {others : List (String × Tree)}
  {nm : String → String} {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ}
  {put : Act σ} {st : State σ}

/-- Separating values from references just permutes the parameter names. -/
private theorem part_names (ps : List (Part σ)) :
    (((ps.filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1)).map (·.1)) ++
     ((ps.filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none).map (·.1))).Perm (ps.map (·.1)) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    cases flag : p.2.2.2 <;>
      simp only [List.filterMap_cons, flag, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.cons_append]
    · exact ih.cons _
    · exact List.perm_middle.trans (ih.cons _)

/-- A formed call gives each parameter one name, whichever arguments are
references. -/
theorem names_once {ps : List (Part σ)} (formed : info.argumentsFormed st = true)
    (values : info.values = ps.filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1))
    (refs : info.refs = ps.filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none) :
    (ps.map (·.1)).Nodup := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, keys⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have once : (info.values.map (·.1) ++ info.refs.map (·.1)).Nodup := of_decide_eq_true keys
  rw [values, refs] at once
  exact (part_names ps).nodup_iff.1 once

def updated (rd : ActReads σ) (fuel : Nat) (old : String) (as : List (Act σ)) (take : Act σ)
    (name : String) (a : Tree) : Option (List (Act σ) × String) :=
  if name == old then some (as ++ [take], old) else atomActs rd name fuel a

theorem update_read (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) :
    ∃ as q take, placeActs rd (nm s!"argument {param}") fuel place = some (as, q) ∧
      q.reading (σ := σ) (nm s!"argument {param}") = some take ∧
      callInfoBy (updated rd fuel (nm s!"argument {param}") as take) dc nm result site = some (acts, info) := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  cases root : q.root <;> cases through : q.through <;> rw [root, through] at h
  all_goals
    obtain ⟨⟨take, put'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases made
  all_goals
    obtain ⟨⟨acts', info'⟩, called, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨as, q, _, hp, ?_, called⟩
    simp only [PlaceAt.reading, root, through, Option.map_some]

theorem old_atom {p : Tree} (is : p.prod = "place") (none_ : rd.measure p = none)
    {old : String} {as : List (Act σ)} {q : PlaceAt} {take : Act σ}
    (placed : placeActs rd old fuel p = some (as, q)) (read : q.reading old = some take) :
    atomActs rd old (fuel + 1) (.node "atom" [p]) = some (as ++ [take], old) := by
  obtain ⟨ps, rfl⟩ := RootTypes.node_of is (by decide)
  rw [atomActs]
  change (match rd.measure (.node "place" ps) with
    | some (b, how) => (measureActs rd old fuel (.node "place" ps) b how).map fun bs => (bs, old)
    | none => do
      let (bs, z) ← placeActs rd old fuel (.node "place" ps)
      return (bs ++ [← z.reading old], old)) = _
  rw [none_]
  simp [placed, read]

/-- The first operand is the read of the target. The rest have exactly the
acts they have in an ordinary call, with no restriction on borrows. -/
theorem update_parts {a : Tree} (args : dc.args = (param, a) :: others)
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put))
    (names : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y)
    (formed : info.argumentsFormed st = true) (is : place.prod = "place") (none_ : rd.measure place = none) :
    ∃ (value : String → Tree → Option (List (Act σ) × String)) (head : Part σ) (ps : List (Part σ)),
      Made value nm info.ctx.params ((param, a) :: others) (head :: ps) ∧
      acts = (head :: ps).flatMap (·.2.1) ∧
      info.values = ((head :: ps).filterMap fun p => if p.2.2.2 then none else some (p.1, p.2.2.1)) ∧
      info.refs = ((head :: ps).filterMap fun p => if p.2.2.2 then some (p.1, p.2.2.1) else none) ∧
      atomActs rd (nm s!"argument {param}") (fuel + 1) (.node "atom" [place]) =
        some (head.2.1, head.2.2.1) ∧
      PartsOf rd fuel (others.map (·.2)) (ps.map fun p => (p.2.1, p.2.2.1)) := by
  obtain ⟨as, q, take, placed, read, call⟩ := update_read h
  obtain ⟨ps, made, actsEq, values, refs⟩ := info_made call
  have once := names_once formed values refs
  rw [made.names, args, List.map_cons] at once
  rw [args] at made
  cases made with
  | cons found first rest =>
    refine ⟨_, _, _, .cons found first rest, actsEq, values, refs, ?_, rest.parts ?_⟩
    · dsimp only
      simp only [updated, BEq.rfl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at first
      rw [← first.1, ← first.2]
      exact old_atom is none_ placed read
    · intro y mem r eq
      have ne : nm s!"argument {y.1}" ≠ nm s!"argument {param}" := fun same =>
        (List.nodup_cons.1 once).1 (List.mem_map.2 ⟨y, mem, names _ _ same⟩)
      rwa [updated, ite_eq_right (fun is => ne (eq_of_beq is))] at eq

end Parts

/-! ## The other arguments -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {u : UpdateCall} {store : Store} {events : List RowEvent} {c : Control SourcePt}

/-- The row's continuation after the update target and all its other arguments. -/
def enterUpdate (u : UpdateCall) (resume : Option SourcePt) (q : Place) (old : Held)
    (args : List (String × Held)) : Row SourcePt :=
  match resume with
  | some r => .finish (.call (entryOf u.fn) (boundArgs u.fn.refParams ((u.param, old) :: args)) [q] r)
  | none => .outside whyNormalExit

theorem entered_update {resume : Option SourcePt} {q : Place} {old : Held} {args : List (String × Held)}
    {t : Store} {acc : List RowEvent} {r : StrandReach}
    (ran : execRow r (enterUpdate u resume q old args) t acc = .ok store events c) :
    t = store ∧ ∃ next, c = .call (entryOf u.fn) (boundArgs u.fn.refParams ((u.param, old) :: args)) [q] next := by
  cases resume with
  | none => cases ran
  | some next =>
    cases ran
    exact ⟨rfl, next, rfl⟩

/-- A successful call gives evidence for every later direct borrow,
including in the walk that read the old value instead of removing it. -/
theorem update_present (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) {resume : Option SourcePt} {q : Place} {old : Held}
    {t initial : Store} {acc : List RowEvent} {names : List (String × String)}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (replay : execRow strand.reach (withArgs (R.params src) (R.source src) f.readAct names fuel u.rest
        (enterUpdate u resume q old)) initial acc = .ok t events c)
    (same : t = store ∨ SameOff q t store) :
    OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
      (R.params src) (R.source src) names fuel (u.rest.map (·.2)) initial := by
  refine arguments_present (fun walk => walk) u.rest replay ?_
  intro args t' acc' end_ x p keys mem
  obtain ⟨eq, next, rfl⟩ := entered_update end_
  rw [eq]
  have keep : store.borrowedThere p = true → t.borrowedThere p = true :=
    same.elim (fun eq => by rw [eq]; exact id) fun off => off.borrowed p
  apply keep
  obtain ⟨live, st', found', _, owes, mode, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found'.symm.trans found)
  obtain ⟨reach, history⟩ := H.runs.owned
  exact call_targets (A := (w.realized src env start received).run) reach history
    (Realized.run_running.mpr ⟨H.reach, live, found, owes, mode, callers, frames⟩) ran x p keys
    (List.mem_append_left _ (List.mem_cons_of_mem _ mem))

/-- Take the remaining arguments, retaining the target's value under the name
of the first parameter. The two stores coincide for a copy, and agree off
the empty destination for a move. The continuation may enter a source
function or pass the values to an instance. -/
theorem update_tail (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) {param : String} {place : Tree} {others : List (String × Tree)}
    (at_ : At R src f.point fn tree rd fuel written)
    (along : FormsProof.Along R src m prior s f st inputs [] (R.reading src m prior s f) inputs)
    {head : Part (R.setting src)} {ps : List (Part (R.setting src))} {name : String} {a : Tree}
    (one : atomActs rd name (fuel + 1) (.node "atom" [place]) = some (head.2.1, head.2.2.1))
    (typed : (f.point.pos, written (placeExpr place)) ∈ typedExprs fn)
    (more : PartsOf rd fuel (others.map (·.2)) (ps.map fun p => (p.2.1, p.2.2.1)))
    (rest : ∀ n ∈ others.map (·.2), n.prod = "atom" ∧ (f.point.pos, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ others.map (·.2), RowOrigin R src f fn rd f.point.pos written n)
    (transfer : FormsProof.OnEdge R src f st (head.2.1 ++ ps.flatMap (·.2.1)))
    (edge : EdgeOf R src m prior s f (head.2.1 ++ ps.flatMap (·.2.1)) st (R.reading src m prior s f) inputs)
    (placed : NamesPlaced rd.names f.readAct st (R.reading src m prior s f) inputs)
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop} {old : Held}
    (first : ActsTaken (R.setting src) st head.2.1 (R.reading src m prior s f) b inputs out)
    (value : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll head.2.1) b v →
      StandsFor rd (st.applyAll head.2.1) (placeExpr place) head.2.2.1 v old)
    {fuel' : Nat} {fin : List (String × Held) → Row SourcePt} {Q : List (String × Held) → Control SourcePt → Prop}
    {t : Store} {acc : List RowEvent}
    (row : RowAt R src m s f strand False (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others
      fin) acc (st.applyAll head.2.1) b)
    (replay : execRow strand.reach (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others
      fin) b.store acc = .ok t events c)
    (present : OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
      (R.params src) (R.source src) rd.names fuel' (others.map (·.2)) b.store)
    (ends : ∀ args t' acc', execRow strand.reach (fin args) t' acc' = .ok t events c →
      t' = t ∧ Q ((param, old) :: args) c ∧ ArgumentStoresAgree t store events c) :
    ∃ b' out' args, Captured R src m prior s f st inputs rd ((param, a) :: others) (head :: ps) b' out' args ∧
      ArgumentStoresAgree b'.store store events c ∧ Q args c := by
  have quiet := Formed.atom_rootless (x := head.2.2.1) one
  have tail : Formed.Rootless (ps.flatMap (·.2.1)) := by
    have h := more.rootless
    rw [List.flatMap_map] at h
    exact h
  obtain ⟨ty, is, node⟩ := edge.on.next.given H.base.accepts H.base.reads H.base.laws at_.found at_.listed typed
    (exprActs_atom.trans one)
  have here : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll head.2.1) b v →
      OperandStands rd (st.applyAll head.2.1) v (.node "atom" [place]) head.2.2.1 old := fun v holds covers =>
    ⟨ty, is, node, (value v holds covers).1, (value v holds covers).2 ty is⟩
  have next := edge.after quiet first
  obtain ⟨wf, formed⟩ := next.on.formed H.base.accepts H.base.reads H.base.laws
  have given := H.for_walk (s := s) at_
    (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
    ready (fun e => e) (fun stands => RowAt.valid stands)
    (fun _ {_ _ _} stands => by
      obtain ⟨u, path, _⟩ := RowAt.stands stands
      exact H.whole s f strand ready found u _ path)
  have walked := arguments_evaluated given (fun n => (operands_taken H.places H.forms H.entries H.selections given n).2)
    (later := []) (fuel := fuel') (k := fin) (st := st.applyAll head.2.1) (b := b)
    (held := out) (acc := acc) more rest origins (by rw [List.append_nil]; exact next) (placed.after first quiet) row
    present
  cases walked with
  | stops why walk _ =>
    have stop : Walks (Q := SourcePt) strand.reach b.store
        (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others) (.stops why) := walk
    cases (stop fin acc).symm.trans replay
  | gives evs xs _ b' out' walk taken _ says _ _ =>
    have walk : Walks (Q := SourcePt) strand.reach b.store
        (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others) (.gives b'.store evs xs) := walk
    obtain ⟨eq, passed, agrees⟩ := ends _ _ _ ((walk fin acc).symm.trans replay)
    subst t
    have all := first.append taken
    obtain ⟨_, step⟩ := transfer
    obtain ⟨_, _, covered⟩ := transfer_covers H.covered R src H.base.accepts H.base.reads H.base.laws H.base.sound
      step along.state (FormsProof.standing_run along.stands) all
    obtain ⟨_, entry, took, _⟩ := FormsProof.acts_back all covered
    have located := FormsProof.places_stay all (Formed.rootless_append quiet tail) covered
    refine ⟨b', out', (param, old) :: xs, ⟨?_, entry, took, located, ?_⟩, agrees, passed⟩
    · rw [List.flatMap_cons]
      exact along.step all fun _ => located
    · rw [List.flatMap_cons, State.applyAll_append]
      intro v holds covers
      obtain ⟨hs, eq, stands⟩ := says v holds covers
      refine ⟨old :: hs, ?_, _, .cons (operand_kept H.base.laws taken wf formed tail here v holds covers) stands⟩
      rw [eq, List.map_cons, List.zip_cons_cons]

theorem at_measure (at_ : At R src f.point fn tree rd fuel written) :
    rd.measure = measured? (R.params src) (R.source src) := by
  have listed := at_.listed
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      rfl
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨_, _, is⟩ := List.mem_map.1 listed
        cases is
        rfl
      · split at listed
        · exact congrArg (fun item : Tree × ActReads (R.setting src) × Nat × SPos × (Tree → Tree) =>
            item.2.1.measure) (List.mem_singleton.1 listed)
        · cases listed

/-- A successful update, including a move of a field or element, passes
the values named by its acts and leaves the destination as its only possible
difference. `ends`, `agrees` and `present` are what the continuation after
the last operand does with them. -/
theorem update_evaluated (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (ordinary : (R.code src).preparationNames f.point = none)
    (found : m.strand? s = some strand) {param : String} {place : Tree} {moves : Bool}
    {others : List (String × Tree)} (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {a : Tree} {dc : DeclaredCall (R.setting src)} (args : dc.args = (param, a) :: others)
    {nm : String → String} {result site ver : String} {put : Act (R.setting src)}
    (read : updateActs rd fuel dc param place nm result site ver = some (before, info, put))
    (names : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y)
    (is : place.prod = "place") (typed : (f.point.pos, written (placeExpr place)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written place)
    (rest : ∀ n ∈ others.map (·.2), n.prod = "atom" ∧ (f.point.pos, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ others.map (·.2), RowOrigin R src f fn rd f.point.pos written n)
    {fuel' : Nat} {fin : Place → Held → List (String × Held) → Row SourcePt}
    {Q : List (String × Held) → Control SourcePt → Prop}
    (row : Code.rowAt (R.code src) f.point f.act =
      takeUpdated (R.params src) (R.source src) f.readAct rd.names fuel' place moves fun q y =>
        withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others (fin q y))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (ends : ∀ q y args t acc v, execRow strand.reach (fin q y args) t acc = .ok v events c →
      t = v ∧ Q ((param, y) :: args) c)
    (agrees : ∀ q y args t acc v, execRow strand.reach (fin q y args) t acc = .ok v events c →
      SameOff q v store → DescribeProof.Took q events → ArgumentStoresAgree v store events c)
    (present : ∀ q y initial t acc,
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others (fin q y)) t acc →
      (initial = t ∨ DescribeProof.Took q acc ∧ SameOff q initial t) →
      ∀ v, execRow strand.reach (withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others (fin q y))
        initial acc = .ok v events c → (v = store ∨ SameOff q v store) →
      OperandsPresent (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes False)
        (R.params src) (R.source src) rd.names fuel' (others.map (·.2)) initial) :
    Ends R src m prior s f st inputs rd before info dc.args Q store events c := by
  let enter := fun q y => withArgs (R.params src) (R.source src) f.readAct rd.names fuel' others (fin q y)
  have actual : Code.rowAt (R.code src) f.point f.act = takeUpdated (R.params src) (R.source src)
      f.readAct rd.names fuel' place moves enter := row
  have none_ : measured? (R.params src) (R.source src) place = none := by
    apply Classical.byContradiction
    intro some_
    have run := ran
    rw [actual, takeUpdated] at run
    exact own_execRow_finishes strand.reach (measured_stops H.base.reads.places.measures some_ _) run
  obtain ⟨value, head, ps, made, rfl, values, refs, one, more⟩ :=
    update_parts args read names (EntryRows.listed_formed H.base.accepts listed state) is
      (by rw [at_measure at_, none_])
  rw [List.flatMap_cons] at listed
  have transfer := EntryRows.listed_transfer H.base.reads listed state
  have on : FormsProof.OnEdge R src f st (head.2.1 ++ ps.flatMap (·.2.1)) := ⟨[], by simpa using transfer⟩
  have edge : EdgeOf R src m prior s f (head.2.1 ++ ps.flatMap (·.2.1)) st (R.reading src m prior s f) inputs :=
    ⟨⟨st, _, [], [], inputs, by simpa using transfer, rfl, .point _ _ state stands.standing, .nil _ _ _⟩,
      fun _ _ _ _ => .inl rfl⟩
  have placed : NamesPlaced rd.names f.readAct st (R.reading src m prior s f) inputs := fun _ _ _ => ⟨fun x r scope =>
    FormsProof.reading_place (edge.on.named H.base.accepts H.base.reads H.base.laws at_.found at_.listed scope).2,
    FormsProof.reading_constant⟩
  have atRow : RowAt R src m s f strand True (takeUpdated (R.params src) (R.source src) f.readAct rd.names
      fuel' place moves enter) [] st (R.reading src m prior s f) := by
    rw [← actual]
    exact ⟨⟨m.store, .entry, FormsProof.keepsComplete_refl _, fun _ => rfl⟩,
      (FormsProof.Stood.start (R := R) (src := src) (m := m) (s := s) (f := f) (st0 := st) (strand := strand)
        (prior := prior) H.base.validity).valid.validWith, ordinary⟩
  have given := H.for_walk (s := s) at_
    (takingWalk H.runs H.tries ready found (H.straight ready found) H.writes)
    ready (fun e => e) (fun stands => stands.valid) (fun no => absurd trivial no)
  rcases target_read (fun n => (operands_taken H.places H.forms H.entries H.selections given n).1) (fuel := fuel') is none_ typed origin one
      edge placed (enter := enter) (moves := moves) atRow with
    ⟨why, stop, _⟩ | ⟨acc, q, y, t, b, out, first, says, path, off, next⟩
  · rw [actual, takeUpdated] at ran
    cases (stop _ []).symm.trans ran
  have run := (CutRow.path_runs path).symm.trans ran
  have replay : ∃ t', execRow strand.reach (enter q y) b.store acc = .ok t' events c ∧
      (t' = store ∨ SameOff q t' store ∧ DescribeProof.Took q events) := by
    rcases off with eq | ⟨took, same⟩
    · rw [eq]
      exact ⟨store, run, .inl rfl⟩
    · obtain ⟨extra, more⟩ := own_execRow_extends _ _ _ _ _ _ _ run
      have both := row_same_off (takes_apart H.runs H.tries ready found q) _ path took same
      rw [run] at both
      obtain ⟨t', replay, kept⟩ := both
      exact ⟨t', replay, .inr ⟨kept, by rw [more]; exact took.more extra⟩⟩
  obtain ⟨last, replay, same⟩ := replay
  obtain ⟨b', out', args', captured, agree, entered⟩ :=
    update_tail H ready found (store := store) (param := param) at_ (H.begin_walk state stands) (a := a) (head := head) (ps := ps)
      one typed more rest origins on edge placed first says (fuel' := fuel') (fin := fin q y) (Q := Q) next replay
      (present q y b.store t acc path off last replay (same.imp id And.left)) (fun xs t' acc' ended => by
        obtain ⟨eq, passed⟩ := ends q y xs t' acc' last ended
        refine ⟨eq, passed, ?_⟩
        rcases same with eq | ⟨apart, took⟩
        · rw [eq]
          exact stores_same _ _ _
        · exact agrees q y xs t' acc' last ended apart took)
  rw [args]
  exact ⟨value, nm, _, b', out', args', made, rfl, values, refs, captured, agree, entered⟩

/-- The row of an update by a source function ends in `enterUpdate`. -/
theorem updateRow_enters {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)}
    {n : Nat} {u : UpdateCall} {resume : Option SourcePt} :
    updateRow (fun q _ => q) prm source act names n u resume =
      takeUpdated prm source act names n u.place u.moves fun q y =>
        withArgs prm source act names n u.rest (enterUpdate u resume q y) := by
  unfold updateRow enterUpdate
  cases resume <;> first | rfl | (unfold entryOf; cases entryWith u.fn; rfl)

end Kernel.DescribeProof.CallTaken
