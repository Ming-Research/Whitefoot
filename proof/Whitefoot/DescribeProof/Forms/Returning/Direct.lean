module

public import Whitefoot.DescribeProof.Forms.Returning.WrittenSlots
public import Whitefoot.DescribeProof.Forms.Returning.Filled
public import Whitefoot.DescribeProof.Forms.Returning.Ends
public import Whitefoot.DescribeProof.Forms.Returning.Roots
public import Whitefoot.DescribeProof.Forms.Returning.Slots
public import Whitefoot.DescribeProof.Forms.Returning.Values

/-!
# A return once its values are known (part L8, #2124)

`returningRow` is the rest of a return's row once it has the values, and
`returningEdges` the edges of its point, whose acts begin with those that made
the values. The row goes to the completion of an atomic block, joins the calls
the activation started, ends the function's scope or ends the activation, and
an edge of the point does the same (`returning_does`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

/-! ## The name of an expression's value -/

section Named

open DescribeProof.Formed

variable {σ : StateSetting}

/-- The acts of an atom give its value the name they are asked to. -/
theorem atom_named (rd : ActReads σ) (name : String) : ∀ (fuel : Nat) (a : Tree),
    Gives (atomActs rd name fuel a) fun x => x.2 = name
  | 0, _ => by
    unfold atomActs
    exact gives_none
  | fuel + 1, a => by
    unfold atomActs
    split
    · split
      · exact gives_map (gives_any _) fun _ _ => rfl
      · exact gives_none
    · split
      · exact gives_map (gives_any _) fun _ _ => rfl
      · split
        · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          exact gives_bind (gives_any _) fun _ _ => gives_some rfl
        · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          dsimp only
          split
          · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            exact gives_bind (gives_any _) fun ⟨_, _⟩ _ => gives_some rfl
          · exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_none
    · split
      · exact gives_map (gives_any _) fun _ _ => rfl
      refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      split
      · split
        · exact gives_some rfl
        · exact gives_none
      · exact gives_none
    · split
      · exact gives_map (gives_any _) fun _ _ => rfl
      · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_none

/-- So do the acts of an expression. -/
theorem expr_named {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : x = name := by
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => x.2 = name from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some rfl
  · exact atom_named rd name fuel _
  · exact gives_bind (gives_any _) fun _ _ => gives_some rfl
  · split
    · split
      · exact gives_none
      · refine gives_bind (gives_any _) fun _ _ => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      unfold exchangeActs
      refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_none
  · exact gives_none

end Named

/-! ## The scope of a return -/

section Scope

variable {fn : SourceFn} {pos : SPos} {s0 : Tree}

/-- A statement that holds no block has one scope at the points where it
evaluates, joins, releases and gives back, but at those where it goes on from
inside an atomic block. -/
theorem level_scope_of {p : Nat} (stands : stmtAt fn.body pos = some s0)
    (plain : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt")
    (away : (if [4, 9, 12, 13, 14].contains p then atomicAround fn.body pos else none) = none)
    (low : ¬ leavePhase 0 ≤ p) (site : p ≠ 5 ∧ p ≠ 6) : pointScopeBy posInfo fn pos p = scopeOfPoint fn pos 0 := by
  have one : (s0.stmt.prod == "for_stmt") = false := beq_eq_false_iff_ne.2 plain.1
  have two : (s0.stmt.prod == "atomic_stmt") = false := beq_eq_false_iff_ne.2 plain.2
  have same : ∀ n, scopeOfPoint fn pos n = scopeOfPoint fn pos 0 := by
    intro n
    unfold scopeOfPoint
    rw [stands]
    simp only [one, two, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have five : (p == 5 || p == 6) = false := by
    rw [beq_eq_false_iff_ne.2 site.1, beq_eq_false_iff_ne.2 site.2]
    rfl
  unfold pointScopeBy
  rw [ite_eq_right low, away]
  dsimp only
  cases info : posInfo fn pos with
  | none => exact same p
  | some i =>
    unfold posInfo at info
    rw [stands] at info
    cases info
    dsimp only
    rw [five, ite_eq_right Bool.false_ne_true]
    split
    · exact same 2
    · rfl

/-- Outside an atomic block it has one scope at all these points. -/
theorem level_scope {p : Nat} (stands : stmtAt fn.body pos = some s0)
    (plain : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt") (none_ : atomicAround fn.body pos = none)
    (low : ¬ leavePhase 0 ≤ p) (site : p ≠ 5 ∧ p ≠ 6) : pointScopeBy posInfo fn pos p = scopeOfPoint fn pos 0 :=
  level_scope_of stands plain (by rw [none_]; split <;> rfl) low site

end Scope

/-! ## The rest of the row -/

/-- What a return's row does once it has the values `hs`. -/
def returningRow (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt) (act : ActId) (s : Tree)
    (hs : List Held) : Row SourcePt :=
  if hs.length != ((List.range fn.results.length).map (returnedSlot act pt.pos)).length then
    .outside "a return of another number of values than its function declares"
  else if (atomicAround fn.body pt.pos).isSome then
    writeAll (((List.range fn.results.length).map (returnedSlot act pt.pos)).zip hs)
      ((if pt.phase == 1 then
          edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (takenNames prm src pt.fn s pt.pos)
        else edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase []) (some ((pt.pos, 12), [])))
  else if startsWhole fn.body then
    writeAll (((List.range fn.results.length).map (returnedSlot act pt.pos)).zip hs)
      (.finish (.goto { pt with phase := 14 }))
  else if (prm.release pt act (returnScope posInfo fn s pt.pos pt.phase
      (takenAt prm src pt.fn fn.body s pt.pos pt.phase))).isEmpty then
    match ownedAll hs with
    | some vs => .finish (.ret vs)
    | none => .outside whyReturnRef
  else
    writeAll (((List.range fn.results.length).map (returnedSlot act pt.pos)).zip hs)
      (.finish (.scopeExit (returnScope posInfo fn s pt.pos pt.phase
          (takenAt prm src pt.fn fn.body s pt.pos pt.phase))
        (prm.release pt act (returnScope posInfo fn s pt.pos pt.phase
          (takenAt prm src pt.fn fn.body s pt.pos pt.phase))) { pt with phase := 4 }))

/-- The edge `k` of the same point, whose acts begin with `acts`. -/
def returningEdges {σ : StateSetting} (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt) (s : Tree)
    (exit : Option SymExit) (acts : List (Act σ)) (k : Nat := 0) : List (SymEdge σ) :=
  if (atomicAround fn.body pt.pos).isSome then mkEdge fn pt [] k (some ((pt.pos, 12), [])) acts none []
  else if startsWhole fn.body then mkEdge fn pt [] k (some ((pt.pos, 14), [])) acts none []
  else if (prm.release pt ([], 0) (returnScope posInfo fn s pt.pos pt.phase
      (takenAt prm src fn.name fn.body s pt.pos pt.phase))).isEmpty then
    exit.toList.map fun x => { src := pt, k, dst := pt, passed := [], acts, call := none, exit := some x }
  else mkEdge fn pt [] k (some ((pt.pos, 4), [])) (acts ++ releasingActs prm fn pt s) none []

theorem count_apart :
    stuckOwner "a return of another number of values than its function declares" ≠ some .operations := by
  decide +kernel

theorem reference_apart : stuckOwner whyReturnRef ≠ some .operations := by decide +kernel

section Direct

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos} {phase : Nat}
  {acc : List RowEvent} {s0 : Tree} {done : List (Act (R.setting src))}

variable (R src m prior s f st0 inputs) in
/-- The row went on by one of the edges `es`, or it ended the activation where
the symbolic code has an end. -/
def Reached (r : StrandReach) (es : List (SymEdge (R.setting src))) (t : Store) (events : List RowEvent)
    (c : Control SourcePt) : Prop :=
  WentWithSlots R src m prior s f st0 inputs r es t events c ∨
    ∃ rs, c = .ret rs ∧ R.EndsAt src m prior s f rs (m.afterRow s t events)

variable (R src m prior s f st0) in
/-- The acts `done`, which made the values of a return and lead to the arrival
`a`, as the rest of the row needs them: an edge of the point begins with them,
and they leave every root where the reading before the row has it.

- `early`: a root that left among them is in scope before no statement. A
  failed propagation ends the root of its outcome.
- `leaves`: nor is it a reference parameter's referent.
- `params`: they place no parameter of the function anew, and the state after
  them has each. -/
structure Made (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) : Prop where
  edge : OnEdge R src f st0 done
  early : ∀ root, .leave root ∈ done → ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ pos, root ∉ rootsBefore fn pos
  leaves : ∀ pre root post, done = pre ++ .leave root :: post → (st0.applyAll pre).formal? root = none
  unopened : ∀ act ∈ done, DescribeProof.Formed.opening act = false
  places : ∀ r, a.place r = (R.reading src m prior s f).place r
  params : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
    ∀ x ∈ sig.params.map (·.1), (∀ act ∈ done, placed act ≠ some x) ∧ HasRoot (st0.applyAll done) x

/-- Acts that place no root are such acts. -/
theorem Made.rootless (laws : StateLaws (R.setting src)) (wf : st0.WellFormed = true)
    (formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
      st0.actsFormed acts = true)
    (edge : OnEdge R src f st0 done) (rootless : DescribeProof.Formed.Rootless done)
    (along : Along R src m prior s f st0 inputs done a held)
    (params : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
      ∀ x ∈ sig.params.map (·.1), HasRoot st0 x) : Made R src m prior s f st0 done a := by
  have fits : st0.actsFormed done = true := by
    obtain ⟨after, there⟩ := edge
    exact formed done after there
  exact {
    edge
    early := fun _ mem => (rootless.within.leaves mem).elim
    leaves := fun _ root _ eq => (rootless.within.leaves (root := root) (by rw [eq]; simp)).elim
    unopened := rootless.within.unopened
    places := fun r => (acts_keep laws along.taken wf fits along.admits).2.2 r (unplaced rootless r)
    params := fun start sig begins same x param =>
      ⟨unplaced rootless x, acts_root laws done wf fits (rootless_stays rootless) (params start sig begins same x param)⟩ }

variable (R src m prior s f) in
/-- No reference a parameter was given on entry selects a place of the bindings
`aside`. -/
def GivenApart (aside : List String) : Prop :=
  ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
    ∀ x ∈ sig.params.map (·.1), ∀ p held, (R.reading src m prior s f).place x = some p →
      (R.reading src m prior s f).entry.get? p = some held → (∀ w, held ≠ .owned w) →
        ∀ q ∈ heldPlaces held, ∀ y ∈ aside, q.root ≠ .binding f.readAct y

/-- The run comes to an end of the activation by the acts a row has taken: the
state after them has each parameter, and the arrival counts the references
passed on entry as the row's records do. The row's store `t` may differ from the
arrival's at the bindings `aside`. -/
theorem ended_along (h : Here R src m prior s f strand fn s0 st0 inputs) (laws : StateLaws (R.setting src))
    (accepts : R.Accepts src) (reads : R.Reads src) (history : ReadsTrace (R.setting src) (R.history src))
    {y : ExitPoint (R.setting src)} (there : y ∈ (R.symbolic src).exits)
    (at_ : { y.point with tag := "" } = SPt.of f.point)
    (into : SymCode.into (R.symbolic src) y.point = .step (SPt.of f.point) done)
    (along : Along R src m prior s f st0 inputs done a held) (formed : st0.actsFormed done = true)
    (made : Made R src m prior s f st0 done a) {aside : List String} {t : Store}
    (beside : Beside f.readAct aside a.store t) (outer : GivenApart R src m prior s f aside)
    (entries : EntriesValidAs m s f.readAct acc (st0.applyAll done) a) {rs : List Owned}
    (value : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      contentIn (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon y.value) =
        some (.owned (packResults rs))) :
    R.EndsAt src m prior s f rs (m.afterRow s t acc) := by
  have entry := (acts_keep laws along.taken h.wellFormed formed along.admits).1
  refine ends_at h laws accepts reads there at_ into along.taken formed
    (fun start sig begins same x param => ⟨(made.params start sig begins same x param).1,
      fun p held' place given refers => ⟨fun q mem => ?_, ?_⟩⟩) value
  · rw [Machine.afterRow_store]
    rw [made.places] at place
    rw [entry] at given
    have off := outer start sig begins same x param p held' place given refers q mem
    exact (beside.get? q.path off).symm
  · obtain ⟨r, mem, eq⟩ := (made.params start sig begins same x param).2
    have one := entries r mem
    rw [eq, h.own] at one
    refine one.trans (Eq.trans ?_ (history _ _).1.symm)
    rw [afterRow_events]

variable (R src m prior s f st0 inputs strand) in
/-- Where an edge of `es` that ends the activation has acts that lead to the
arrival `a`, which the row's store `t` differs from only at the bindings
`aside`, a row that returns there ends it as the symbolic code does. The edges
of the point do (`ends_listed`). So do those of a statement's first row at the
point of its second, whose own edges let what the first held leave last. -/
def EndsBy (es : List (SymEdge (R.setting src))) : Prop :=
  ∀ e ∈ es, ∀ x, e.exit = some x → e.call = none → ∀ (a : ArrivalAt (R.setting src)) (held : SValuation → Prop)
    (aside : List String) (t : Store) (acc : List RowEvent) (rs : List Owned),
    Along R src m prior s f st0 inputs e.acts a held → st0.actsFormed e.acts = true →
    Made R src m prior s f st0 e.acts a →
    RowLeaves m s f.readAct acc t (st0.applyAll e.acts) a [] aside [] → GivenApart R src m prior s f aside →
    EntriesValidAs m s f.readAct acc (st0.applyAll e.acts) a →
    (∀ v, held v → CoversUnder (R.setting src) (st0.applyAll e.acts) a v →
      contentIn (evalAll (R.setting src) v (st0.applyAll e.acts)) ((st0.applyAll e.acts).canon x.value) =
        some (.owned (packResults rs))) →
    execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t acc (.ret rs) →
    R.EndsAt src m prior s f rs (m.afterRow s t acc)

/-- The edges of the point end the activation so. -/
theorem ends_listed (h : Here R src m prior s f strand fn s0 st0 inputs) (laws : StateLaws (R.setting src))
    (accepts : R.Accepts src) (reads : R.Reads src) (history : ReadsTrace (R.setting src) (R.history src))
    {es : List (SymEdge (R.setting src))}
    (among : ∀ e ∈ es, e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) :
    EndsBy R src m prior s f st0 inputs strand es := by
  intro e mem x exit noCall a held aside t acc rs along formed made left outer entries value _
  obtain ⟨y, there, at_, val, into⟩ := exit_end h accepts reads (among e mem) exit noCall
  refine ended_along h laws accepts reads history there at_ into along formed made left.beside outer entries ?_
  rw [val]
  exact value

/-- An edge of some is one of all. -/
theorem went_among {r : StrandReach} {es es' : List (SymEdge (R.setting src))} (among : ∀ e ∈ es, e ∈ es') {t : Store}
    {events : List RowEvent} {c : Control SourcePt} (went : WentWithSlots R src m prior s f st0 inputs r es t events c) :
    WentWithSlots R src m prior s f st0 inputs r es' t events c := by
  obtain ⟨e, mem, rest⟩ := went
  exact ⟨e, among e mem, rest⟩

/-- At an atomic exit, the edge can clear bindings after the slot writes. -/
private theorem atomic_slots (h : Here R src m prior s f strand fn s0 st0 inputs)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (stands : stmtAt fn.body pos = some s0)
    (named : name = fn.name) (release : ReleasesLeaving (R.params src) f.readAct)
    {hs : List Held} {u t : Store} (count : hs.length = fn.results.length)
    (writes : SlotWrites f.readAct (((List.range fn.results.length).zip hs).map fun q =>
      (hiddenName s!"ret{q.1}" pos, q.2)) u t)
    (value : ∀ x, statementExit (R.params src) (R.stateParams src) (R.source src) fn pos
        (RootTypes.rowStmt fn pos s0) = some x →
      ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
        ReturnContents (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon x.value) hs)
    (formed : st0.actsFormed done = true) {k : Nat} {hidden shown : List String}
    (step : Does strand.reach (WentBy R src m prior s f st0 inputs none done a held shown [] strand.reach
      (mkEdge fn ⟨name, pos, phase, none⟩ [] k (some ((pos, 12), [])) done none [])) (R.SiteReached src)
      (edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase hidden (some ((pos, 12), []))) t acc) :
    Does strand.reach (Reached R src m prior s f st0 inputs strand.reach
      (mkEdge fn ⟨name, pos, phase, none⟩ [] k (some ((pos, 12), [])) done none [])) (R.SiteReached src)
      (edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase hidden (some ((pos, 12), []))) t acc := by
  refine ⟨?_, step.2⟩
  intro t' events c ran
  obtain ⟨e, mem, call, exit, opens, own, roots, aside, _, _, going⟩ := step.1 _ _ _ ran
  have shape := mem
  simp only [mkEdge, Option.map_some, Formed.stays_here stands, Option.toList_some, List.map_cons,
    List.map_nil, List.mem_singleton] at shape
  have store := after_jump stands release ran
  unfold edge at ran
  rw [Option.map_some, Formed.stays_here stands] at ran
  dsimp only [List.nil_append] at ran
  have same : t' = t := by split at ran <;> cases ran <;> rfl
  subst t'
  subst e
  exact .inl (h.written_go reads laws stands count writes value (.nil _ _ _) (List.append_nil _).symm
    formed mem call exit opens rfl named rfl (.inr (.inr (.inl rfl))) store going)

/-- **A return that has its values goes on, or ends, as an edge of its point
does.** The acts `done` made the values, and `exit` names the one value the
activation returns.

- `es`, `edges`: the edges of the point, those of a return among them.
- `ends`: an end of the activation by one of them is one of the symbolic code.
- `made`: what the acts are to the rest of the row.
- `apart`, `off`: no reference selects a place of the bindings the row keeps
  the values in or took them from, and the state has none of them.
- `reserved`: these have names no reference is formed of.
- `inScope`: each binding of the scope is a root of the state.
- `beside`, `outer`: the row's store `t` differs from the arrival's at bindings
  `aside`, to which no reference given on entry refers.
- `stays`: outside an atomic statement, the state where the row goes on once
  it has released what is in scope has the bindings of the scope that the state here has. -/
theorem returning_does (h : Here R src m prior s f strand fn s0 st0 inputs)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, none⟩ pi rd fuel written)
    (reads : R.Reads src)
    (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt")
    (low : phase = 0 ∨ phase = 1 ∨ phase = 17) (each : ReleasesEach (R.params src))
    {exit : Option SymExit} {k : Nat} {es : List (SymEdge (R.setting src))}
    (ends : EndsBy R src m prior s f st0 inputs strand es)
    (given : ∀ e ∈ es, EdgeListed R src f st0 e)
    (namesExit : (statementExit (R.params src) (R.stateParams src) (R.source src) fn pos
      (RootTypes.rowStmt fn pos s0)).map (·.value) = exit.map (·.value))
    (edges : ∀ e ∈ returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done k, e ∈ es)
    (some_ : returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done k ≠ [])
    (made : Made R src m prior s f st0 done a) {aside : List String} (kept_ : ∀ x ∈ slotNames fn pos, x ∈ aside)
    (apart : ReturnSlotsUnselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct
      (slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos))
    (off : ∀ x ∈ aside ++ takenNames (R.params src) (R.source src) name pi.stmt pos, ¬ HasRoot (st0.applyAll done) x)
    (reserved : ∀ x ∈ aside ++ takenNames (R.params src) (R.source src) name pi.stmt pos, ¬ OpenName x)
    (inScope : ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], HasRoot (st0.applyAll done) x)
    (outer : GivenApart R src m prior s f aside)
    (names : ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], referentBinding x = none)
    (stays : (atomicAround fn.body pos).isSome = false → ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [],
      HasRoot (st0.applyAll done) x → ∀ next,
      R.stateAt src (SPt.of { fn := name, pos, phase := 4 }) = some next → (next.rootVer x).isSome = true)
    {hs : List Held} (along : Along R src m prior s f st0 inputs done a held) {t : Store}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) t acc)
    (beside : Beside f.readAct aside a.store t) (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (entries : EntriesValidAs m s f.readAct acc (st0.applyAll done) a)
    (value : ∀ x, exit = some x → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      ReturnContents (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon x.value) hs) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach es) (R.SiteReached src)
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) t acc := by
  have named : name = fn.name := row.named
  have low' : ¬ leavePhase 0 ≤ phase := by
    unfold leavePhase
    omega
  have give : s0.stmt.prod ≠ "give_stmt" := by
    rcases kind with kind | kind <;> rw [kind] <;> decide
  have block : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" := by
    rcases kind with kind | kind <;> rw [kind] <;> decide
  have mine : ∀ e ∈ returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done k,
      EdgeListed R src f st0 e := fun e mem => given e (edges e mem)
  have places := made.places
  have formed : st0.actsFormed done = true := by
    obtain ⟨after, there⟩ := made.edge
    exact row.formed done after there
  -- The bindings the values are kept in.
  have kept : ((List.range fn.results.length).map (returnedSlot f.readAct pos)).zip hs =
      (((List.range fn.results.length).zip hs).map fun q => (hiddenName s!"ret{q.1}" pos, q.2)).map
        fun p => (Place.binding f.readAct p.1, p.2) :=
    slots_pairs f.readAct (fun i => hiddenName s!"ret{i}" pos) _ hs
  have inside := slots_inside fn pos hs
  have spare : ReturnSlotsUnselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct (slotNames fn pos) :=
    apart.fewer fun x mem => List.mem_append_left _ mem
  have absent : ∀ x ∈ slotNames fn pos, ¬ HasRoot (st0.applyAll done) x := fun x mem =>
    off x (List.mem_append_left _ (kept_ x mem))
  have valid' : ∀ more, (∀ q, (∀ x ∈ slotNames fn pos, q ≠ Root.binding f.readAct x) →
      refValid (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace q =
        refValid (m.emit s (acc.map RowEvent.toEvKind)).trace q) →
      ValidAs m s f.readAct (acc ++ more) (st0.applyAll done) a := fun more same r mem =>
    (valid r mem).trans (same (.binding f.readAct r.1) fun x hx is =>
      absent x hx ⟨r, mem, (Root.binding.inj is).2⟩).symm
  have total : ∀ {t2}, Beside f.readAct (slotNames fn pos) t t2 → Beside f.readAct aside a.store t2 := fun more =>
    beside.trans (sameOn_fewer more fun _ ne x mem => ne x (kept_ x mem))
  have left : ∀ t2 more, Beside f.readAct (slotNames fn pos) t t2 →
      ValidAs m s f.readAct (acc ++ more) (st0.applyAll done) a →
      RowLeaves m s f.readAct (acc ++ more) t2 (st0.applyAll done) a [] aside [] :=
    fun t2 more beside valid => ⟨by rw [List.append_nil]; exact valid, total beside, fun x mem =>
      .inr ⟨reserved x (List.mem_append_left _ mem), fun r there is => off x (List.mem_append_left _ mem) ⟨r, there, is⟩⟩, fun _ _ no => by cases no⟩
  refine Does.weaken (Post := Reached R src m prior s f st0 inputs strand.reach
    (returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done k)) ?_
    fun _ _ _ went => went.imp (went_among edges) id
  unfold returningEdges at some_ mine ⊢
  revert path
  unfold returningRow
  try dsimp only
  try dsimp only at some_ mine
  by_cases count : (hs.length != ((List.range fn.results.length).map (returnedSlot f.readAct pos)).length) = true
  · rw [ite_eq_left count]
    exact fun _ => does_outside fun owner => absurd owner count_apart
  rw [ite_eq_right count, kept]
  have length : hs.length = fn.results.length := by simpa using count
  have saved : ∀ x, statementExit (R.params src) (R.stateParams src) (R.source src) fn pos
        (RootTypes.rowStmt fn pos s0) = some x →
      ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
        ReturnContents (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon x.value) hs := by
    intro x hx
    rw [hx, Option.map_some] at namesExit
    obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.1 namesExit.symm
    rw [← eq]
    exact value y hy
  by_cases atomic : (atomicAround fn.body pos).isSome = true
  · -- To the completion of the block it leaves.
    rw [ite_eq_left atomic] at some_ mine ⊢
    rw [ite_eq_left atomic]
    intro path
    obtain ⟨hidden, isHidden⟩ : ∃ hidden : List String, (if phase == 1 then
        takenNames (R.params src) (R.source src) name pi.stmt pos else []) = hidden := ⟨_, rfl⟩
    have jumps : (if phase == 1 then
          edge (fun (q : SourcePt) _ => q) (R.params src) posInfo fn f.readAct pos phase
            (takenNames (R.params src) (R.source src) name pi.stmt pos)
        else edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase []) (some ((pos, 12), [])) =
        edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase (hidden ++ []) (some ((pos, 12), [])) := by
      rw [← isHidden, List.append_nil]
      split <;> rfl
    rw [jumps] at path ⊢
    refine does_slots (s := s) row.plain spare _ inside path fun t more _ beside writes same => ?_
    refine atomic_slots (shown := hidden) h reads row.laws stands named row.released length writes saved formed ?_
    refine does_edge_by (pt := ⟨name, pos, phase, none⟩) (k := k) (owns := []) (hidden := hidden) (established := [])
      (extra := []) (first := []) (aside := aside) row.named rfl row.released (fun x mem => ?_)
      (fun _ h => by cases h)
      (fun q ph x mem => (row.bindings q ph x mem).1) (fun _ h => by cases h) made.early made.leaves made.unopened places
      along (left t more beside (valid' more same)) fun e mem => by
        rw [List.map_nil, List.append_nil] at mem
        exact mem
    suffices inside : x ∈ takenNames (R.params src) (R.source src) name pi.stmt pos from
      ⟨reserved x (List.mem_append_right _ inside), fun y there is =>
        off x (List.mem_append_right _ inside) ⟨y, there, is⟩⟩
    rw [← isHidden] at mem
    split at mem
    · exact mem
    · cases mem
  have outside : atomicAround fn.body pos = none := by
    cases around : atomicAround fn.body pos with
    | none => rfl
    | some _ => exact absurd (by rw [around]; rfl) atomic
  rw [ite_eq_right atomic] at some_ mine ⊢
  rw [ite_eq_right atomic]
  have quiet : ∀ q, q = 14 ∨ q = 4 → leavingRootsBy posInfo fn pos phase pos q [] = [] := fun q is =>
    leaving_same stands give low' (by rcases is with rfl | rfl <;> rfl)
      ((level_scope stands block outside low' (by omega)).trans
        (level_scope stands block outside (by unfold leavePhase; omega) (by omega)).symm)
  by_cases joins : startsWhole fn.body = true
  · -- To the join of the calls the activation started.
    rw [ite_eq_left joins] at some_ mine ⊢
    rw [ite_eq_left joins]
    intro path
    refine does_slots (s := s) row.plain spare _ inside path fun t more _ beside writes same => ?_
    rw [mkEdge_here stands (quiet 14 (.inl rfl))]
    refine does_finish (.inl (h.written_go (own := []) (extra := []) (roots := []) (aside := aside)
      reads row.laws stands length writes saved (.nil _ _ _) (List.append_nil _).symm formed
      (List.mem_singleton.2 rfl) rfl rfl (DescribeProof.Formed.opens_none made.unopened)
      rfl named rfl (.inr (.inr (.inr rfl))) (fun _ _ got => got) {
        acts := ⟨[], (List.append_nil _).symm, .refl _⟩
        early := made.early
        leaves := made.leaves
        extras := fun _ h => by cases h
        bound := fun _ mem => by cases mem
        leads := .inl ⟨.inl rfl, rfl⟩
        hidden := fun _ mem => by cases mem
        along
        places
        left := left t more beside (valid' more same) }))
  rw [ite_eq_right joins] at some_ mine ⊢
  rw [ite_eq_right joins]
  obtain ⟨slots, isSlots⟩ : ∃ slots, takenAt (R.params src) (R.source src) name fn.body pi.stmt pos phase = slots :=
    ⟨_, rfl⟩
  obtain ⟨scope, isScope⟩ : ∃ scope, returnScope posInfo fn pi.stmt pos phase [] = scope := ⟨_, rfl⟩
  have split_ : returnScope posInfo fn pi.stmt pos phase slots = slots ++ scope := by
    rw [← isScope]
    rfl
  rw [← named, isSlots, split_,
    owes_same each ⟨name, pos, phase, none⟩ ([], 0) f.readAct] at some_ mine ⊢
  by_cases owes : ((R.params src).release ⟨name, pos, phase, none⟩ f.readAct (slots ++ scope)).isEmpty = true
  · -- Nothing is released: the activation ends here.
    rw [ite_eq_left owes] at some_ mine ⊢
    rw [ite_eq_left owes]
    intro path
    cases values : ownedAll hs with
    | none => exact does_outside fun owner => absurd owner reference_apart
    | some rs =>
      rw [values] at path
      have ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t acc (.ret rs) := by
        rw [runs_from path]
        rfl
      refine does_finish (.inr ⟨rs, rfl, ?_⟩)
      cases gives : exit with
      | none =>
        rw [gives] at some_
        exact absurd rfl some_
      | some x =>
        rw [gives] at mine
        obtain ⟨e, isE⟩ : ∃ e : SymEdge (R.setting src), e = {
            src := ⟨name, pos, phase, none⟩
            k
            dst := ⟨name, pos, phase, none⟩
            passed := []
            acts := done
            call := none
            exit := some x } := ⟨_, rfl⟩
        have mem : e ∈ (some x).toList.map fun x => ({
            src := ⟨name, pos, phase, none⟩
            k
            dst := ⟨name, pos, phase, none⟩
            passed := []
            acts := done
            call := none
            exit := some x } : SymEdge (R.setting src)) := List.mem_singleton.2 isE
        have mem' : e ∈ es := by
          refine edges e ?_
          unfold returningEdges
          try dsimp only
          rw [ite_eq_right atomic, ite_eq_right joins, ← named, isSlots, split_,
            owes_same each ⟨name, pos, phase, none⟩ ([], 0) f.readAct, ite_eq_left owes, gives]
          exact mem
        subst isE
        exact ends _ mem' x rfl rfl a held aside t acc rs along formed made
          (by simpa only [List.append_nil] using left t [] (.refl _) (valid' [] fun _ _ => by rw [List.append_nil]))
          outer entries (fun v holds covers => (value x gives v holds covers).owned (ownedAll_eq values)) ran
  · -- What is in scope is released.
    rw [ite_eq_right owes] at some_ mine ⊢
    rw [ite_eq_right owes]
    intro path
    refine does_slots (s := s) row.plain spare _ inside path fun t more path beside writes same => ?_
    obtain ⟨ver, isVer⟩ : ∃ ver : String → String, ver = fun r => s!"{pos}.{phase} {s!"{r} released"}" := ⟨_, rfl⟩
    obtain ⟨rs, isRs⟩ : ∃ rs, releasedRoots (R.params src) ⟨name, pos, phase, none⟩ scope = rs := ⟨_, rfl⟩
    have acts : (releasingActs (R.params src) fn ⟨name, pos, phase, none⟩ pi.stmt : List (Act (R.setting src))) =
        rs.map fun r => Act.write r [] .consumed (ver r) := by
      unfold releasingActs
      dsimp only
      rw [isScope, isRs, isVer]
    rw [mkEdge_here stands (quiet 4 (.inr rfl)), acts] at mine ⊢
    have ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
        .ok t (acc ++ more) (.scopeExit (slots ++ scope)
          ((R.params src).release ⟨name, pos, phase, none⟩ f.readAct (slots ++ scope)) { fn := name, pos, phase := 4 }) := by
      rw [runs_from path]
      rfl
    have within_slots : ∀ x ∈ slots, x ∈ takenNames (R.params src) (R.source src) name pi.stmt pos := fun x mem => by
      rw [← isSlots] at mem
      unfold takenAt at mem
      split at mem
      · exact mem
      · cases mem
    replace stays := stays (Bool.eq_false_iff.2 atomic)
    rw [isScope] at names stays inScope
    obtain ⟨e, isE⟩ : ∃ e : SymEdge (R.setting src), e = {
        src := ⟨name, pos, phase, none⟩
        k
        dst := { fn := name, pos, phase := 4 }
        passed := []
        acts := done ++ rs.map fun r => Act.write r [] .consumed (ver r)
        owns := [] } := ⟨_, rfl⟩
    rw [← isE] at mine ⊢
    have acts_ : e.acts = done ++ rs.map fun r => Act.write r [] .consumed (ver r) := by rw [isE]
    have first : OnEdge R src f st0 (done ++ rs.map fun r => Act.write r [] .consumed (ver r)) := by
      obtain ⟨acts', begins, _, there⟩ := mine e (List.mem_singleton.2 rfl)
      obtain ⟨after, same⟩ := begins.2 (by rw [isE])
      rw [acts_] at same
      exact ⟨after, by rw [← same]; exact there⟩
    have shut : e.opens = [] := by
      refine DescribeProof.Formed.opens_none fun act mem => ?_
      rw [acts_] at mem
      rcases List.mem_append.1 mem with mem | mem
      · exact made.unopened act mem
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
        rfl
    obtain ⟨b, out, tail, going⟩ := releases_go (aside := aside) (ver := ver) row.writes row.ready row.at_
      row.plain row.formed each rfl isRs ran acts_ (by rw [isE]) first
      made.early made.leaves along places (valid' more same) (total beside) (fun x mem => off x (List.mem_append_left _ mem))
      (fun x mem => off x (List.mem_append_right _ (within_slots x mem)))
      (fun x mem => reserved x ((List.mem_append.1 mem).elim (List.mem_append_left _) fun mem =>
        List.mem_append_right _ (within_slots x mem))) inScope
      (fun x mem => apart.after path x (List.mem_append_right _ (within_slots x mem))) names stays
    obtain ⟨after, there⟩ := first
    refine does_finish (.inl (h.written_go reads row.laws stands length writes saved tail rfl
      (row.formed _ after there) (List.mem_singleton.2 rfl) (by rw [isE]) (by rw [isE]) shut
      (by rw [isE]) (by rw [isE]; exact named) (by rw [isE]) (by rw [isE]; exact .inl rfl)
      ?_ going))
    intro r v
    refine saved_before _ ?_
    intro p mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    obtain ⟨_, _, eq⟩ := row.released _ _ x hx
    rw [eq]
    rfl

end Direct

end FormsProof

end Kernel
