import Whitefoot.DescribeProof.Forms.Returning.Ends
import Whitefoot.DescribeProof.Forms.Returning.Roots
import Whitefoot.DescribeProof.Forms.Returning.Slots
import Whitefoot.DescribeProof.Forms.Returning.Values

/-!
# A return once its values are known (part L8, #2124)

`returningRow` is the rest of a return's row once it has the values, and
`returningEdges` the edges of its point, whose acts begin with those that made
the values. The row goes to the completion of an atomic block, joins the calls
the activation started, ends the function's scope or ends the activation, and
an edge of the point does the same (`returning_does`).
-/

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
      · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
        refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · exact gives_bind (gives_any _) fun _ _ => gives_some rfl
        · exact gives_bind (gives_any _) fun _ _ => gives_some rfl
    · exact gives_none
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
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
evaluates, joins, releases and gives back, outside an atomic block. -/
theorem level_scope {p : Nat} (stands : stmtAt fn.body pos = some s0)
    (plain : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt") (none_ : atomicAround fn.body pos = none)
    (low : ¬ leavePhase 0 ≤ p) (site : p ≠ 5 ∧ p ≠ 6) : pointScopeBy posInfo fn pos p = scopeOfPoint fn pos 0 := by
  have one : (s0.stmt.prod == "for_stmt") = false := beq_eq_false_iff_ne.2 plain.1
  have two : (s0.stmt.prod == "atomic_stmt") = false := beq_eq_false_iff_ne.2 plain.2
  have same : ∀ n, scopeOfPoint fn pos n = scopeOfPoint fn pos 0 := by
    intro n
    unfold scopeOfPoint
    rw [stands]
    simp only [one, two, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have away : (if [4, 9, 12, 13, 14].contains p then atomicAround fn.body pos else none) = none := by
    rw [none_]
    split <;> rfl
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
      (.finish (.join { pt with phase := 9 }))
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

/-- The edge of the same point, whose acts begin with `acts`. -/
def returningEdges {σ : StateSetting} (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt) (s : Tree)
    (exit : Option SymExit) (acts : List (Act σ)) : List (SymEdge σ) :=
  if (atomicAround fn.body pt.pos).isSome then mkEdge fn pt [] 0 (some ((pt.pos, 12), [])) acts none []
  else if startsWhole fn.body then mkEdge fn pt [] 0 (some ((pt.pos, 9), [])) acts none []
  else if (prm.release pt ([], 0) (returnScope posInfo fn s pt.pos pt.phase
      (takenAt prm src fn.name fn.body s pt.pos pt.phase))).isEmpty then
    exit.toList.map fun x => { src := pt, k := 0, dst := pt, passed := [], acts, call := none, exit := some x }
  else mkEdge fn pt [] 0 (some ((pt.pos, 4), [])) (acts ++ releasingActs prm fn pt s) none []

theorem count_apart :
    stuckOwner "a return of another number of values than its function declares" ≠ some .operations := by
  decide +kernel

theorem reference_apart : stuckOwner whyReturnRef ≠ some .operations := by decide +kernel

section Direct

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos} {phase : Nat}
  {acc : List RowEvent} {s0 : Tree} {done : List (Act (R.setting src))}

variable (R src m prior s f st0 inputs) in
/-- The row went on by one of the edges `es`, or it ended the activation where
the symbolic code has an end. -/
def Reached (r : StrandReach) (es : List (SymEdge (R.setting src))) (t : Store) (events : List RowEvent)
    (c : Control SourcePt) : Prop :=
  Went R src m prior s f st0 inputs r es t events c ∨
    ∃ rs, c = .ret rs ∧ R.EndsAt src m prior s f rs (m.afterRow s t events)

/-- The run comes to an end of the activation by the acts a row has taken, none
of which places a root: the state after them has each parameter, and the
arrival counts the references passed on entry as the row's records do. -/
theorem ended_along (h : Here R src m prior s f strand fn s0 st0 inputs) (laws : StateLaws (R.setting src))
    (accepts : R.Accepts src) (reads : R.Reads src) (history : ReadsTrace (R.setting src) (R.history src))
    {y : ExitPoint (R.setting src)} (there : y ∈ (R.symbolic src).exits)
    (at_ : { y.point with tag := "" } = SPt.of f.point)
    (into : SymCode.into (R.symbolic src) y.point = .step (SPt.of f.point) done)
    (along : Along R src m prior s f st0 inputs done a held) (formed : st0.actsFormed done = true)
    (rootless : DescribeProof.Formed.Rootless done)
    (entries : EntriesValidAs m s f.readAct acc (st0.applyAll done) a)
    (params : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
      ∀ x ∈ sig.params.map (·.1), HasRoot st0 x) {rs : List Owned}
    (value : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      contentIn (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon y.value) =
        some (.owned (packResults rs))) :
    R.EndsAt src m prior s f rs (m.afterRow s a.store acc) := by
  refine ends_at h laws accepts reads there at_ into along.taken formed
    (fun start sig begins same x param => ⟨unplaced rootless x, fun p held' _ _ _ => ⟨fun q _ => ?_, ?_⟩⟩) value
  · rw [Machine.afterRow_store]
  · obtain ⟨r, mem, eq⟩ := acts_root laws done h.wellFormed formed (rootless_stays rootless)
      (params start sig begins same x param)
    have one := entries r mem
    rw [eq, h.own] at one
    refine one.trans (Eq.trans ?_ (history _ _).1.symm)
    rw [afterRow_events]

/-- **A return that has its values goes on, or ends, as an edge of its point
does.** The acts `done` made the values, and `exit` names the one value the
activation returns.

- `apart`, `off`: no reference selects a place of the bindings the row keeps
  the values in or took them from, and the state has none of them.
- `stays`: the state where the row goes on once it has released what is in
  scope has the bindings of the scope that the state here has.
- `owned`: what the row releases holds no reference.
- `params`: the state has the function's parameters. -/
theorem returning_does (h : Here R src m prior s f strand fn s0 st0 inputs)
    (row : AtRow R src env m prior s f st0 strand fn ⟨name, pos, phase, none⟩ pi rd fuel written)
    (accepts : R.Accepts src) (reads : R.Reads src) (history : ReadsTrace (R.setting src) (R.history src))
    (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt")
    (arms : (testKind? s0.stmt).getD s0.stmt.prod = "match_stmt" → armsOf s0.stmt ≠ [])
    (low : phase = 0 ∨ phase = 1 ∨ phase = 17) (each : ReleasesEach (R.params src))
    (listed : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel)
    {exit : Option SymExit}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel =
      returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done)
    (rootless : DescribeProof.Formed.Rootless done)
    (apart : Unselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct
      (slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos))
    (off : ∀ x ∈ slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos,
      ¬ HasRoot (st0.applyAll done) x)
    (names : ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], referentBinding x = none)
    (stays : ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], HasRoot (st0.applyAll done) x → ∀ next,
      R.stateAt src (SPt.of { fn := name, pos, phase := 4 }) = some next → (next.rootVer x).isSome = true)
    (owned : ∀ t events gone rel next, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok t events (.scopeExit gone rel next) → ∀ x ∈ rel, ∀ h, t.root? x.1.root = some h → h.targets = none)
    (params : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
      ∀ x ∈ sig.params.map (·.1), HasRoot st0 x)
    {hs : List Held} (along : Along R src m prior s f st0 inputs done a held)
    (stood : Stood R src m s f st0 strand
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) acc done a)
    (value : ∀ x rs, exit = some x → hs = rs.map Held.owned → ∀ v, held v →
      CoversUnder (R.setting src) (st0.applyAll done) a v →
        contentIn (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon x.value) =
          some (.owned (packResults rs))) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) a.store acc := by
  have named : name = fn.name := row.named
  have within := rootless.within
  have low' : ¬ leavePhase 0 ≤ phase := by
    unfold leavePhase
    omega
  have give : s0.stmt.prod ≠ "give_stmt" := by
    rcases kind with kind | kind <;> rw [kind] <;> decide
  have block : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" := by
    rcases kind with kind | kind <;> rw [kind] <;> decide
  have some_ := row.some_
  have mine := row.listed
  rw [edges] at some_ mine
  have formed_ : ∀ e ∈ returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done,
      ∀ more, e.acts = done ++ more → st0.actsFormed done = true := by
    intro e mem more acts
    obtain ⟨acts', begins, there⟩ := mine e mem
    obtain ⟨after, eq⟩ := begins.1 done more acts within.plain
    exact row.formed done after (eq ▸ there)
  have places : ∀ r, a.place r = (R.reading src m prior s f).place r := by
    obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil _ some_
    have begins : ∃ more, e.acts = done ++ more := by
      unfold returningEdges at mem
      split at mem
      · obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.1 mem
        exact ⟨_, rfl⟩
      · split at mem
        · obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.1 mem
          exact ⟨_, rfl⟩
        · split at mem
          · obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
            exact ⟨[], (List.append_nil _).symm⟩
          · obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.1 mem
            exact ⟨_, List.append_assoc _ _ _⟩
    obtain ⟨more, acts⟩ := begins
    intro r
    exact (acts_keep row.laws along.taken row.wellFormed (formed_ e mem more acts) along.admits).2.2 r
      (unplaced rootless r)
  -- The bindings the values are kept in.
  have kept : ((List.range fn.results.length).map (returnedSlot f.readAct pos)).zip hs =
      (((List.range fn.results.length).zip hs).map fun q => (hiddenName s!"ret{q.1}" pos, q.2)).map
        fun p => (Place.binding f.readAct p.1, p.2) :=
    slots_pairs f.readAct (fun i => hiddenName s!"ret{i}" pos) _ hs
  have inside := slots_inside fn pos hs
  have spare : Unselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct (slotNames fn pos) :=
    apart.fewer fun x mem => List.mem_append_left _ mem
  have absent : ∀ x ∈ slotNames fn pos, ¬ HasRoot (st0.applyAll done) x := fun x mem =>
    off x (List.mem_append_left _ mem)
  have valid : ∀ more, (∀ q, (∀ x ∈ slotNames fn pos, q ≠ Root.binding f.readAct x) →
      refValid (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace q =
        refValid (m.emit s (acc.map RowEvent.toEvKind)).trace q) →
      ValidAs m s f.readAct (acc ++ more) (st0.applyAll done) a := fun more same r mem =>
    (stood.valid r mem).trans (same (.binding f.readAct r.1) fun x hx is =>
      absent x hx ⟨r, mem, (Root.binding.inj is).2⟩).symm
  have left : ∀ t more, Beside f.readAct (slotNames fn pos) a.store t →
      ValidAs m s f.readAct (acc ++ more) (st0.applyAll done) a →
      RowLeaves m s f.readAct (acc ++ more) t (st0.applyAll done) a [] (slotNames fn pos) [] :=
    fun t more beside valid => ⟨by rw [List.append_nil]; exact valid, beside, fun x mem => .inr fun r there is =>
      absent x mem ⟨r, there, is⟩⟩
  rw [edges]
  unfold returningEdges at some_ mine formed_ ⊢
  revert stood
  unfold returningRow
  try dsimp only
  try dsimp only at some_ mine formed_
  by_cases count : (hs.length != ((List.range fn.results.length).map (returnedSlot f.readAct pos)).length) = true
  · rw [ite_eq_left count]
    exact fun _ => does_outside fun owner => absurd owner count_apart
  rw [ite_eq_right count, kept]
  by_cases atomic : (atomicAround fn.body pos).isSome = true
  · -- To the completion of the block it leaves.
    rw [ite_eq_left atomic] at some_ mine formed_ ⊢
    rw [ite_eq_left atomic]
    intro stood
    obtain ⟨hidden, isHidden⟩ : ∃ hidden : List String, (if phase == 1 then
        takenNames (R.params src) (R.source src) name pi.stmt pos else []) = hidden := ⟨_, rfl⟩
    have jumps : (if phase == 1 then
          edge (fun (q : SourcePt) _ => q) (R.params src) posInfo fn f.readAct pos phase
            (takenNames (R.params src) (R.source src) name pi.stmt pos)
        else edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase []) (some ((pos, 12), [])) =
        edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase (hidden ++ []) (some ((pos, 12), [])) := by
      rw [← isHidden, List.append_nil]
      split <;> rfl
    have path := stood.path
    rw [jumps] at path ⊢
    refine does_slots (s := s) row.plain spare _ inside path fun t more _ beside same => ?_
    refine Does.weaken ?_ fun _ _ _ went => .inl went
    refine does_edge (pt := ⟨name, pos, phase, none⟩) (k := 0) (owns := []) (hidden := hidden) (established := [])
      (extra := []) (first := []) (aside := slotNames fn pos) row.named rfl row.released (fun x mem y there is => ?_) (fun _ h => by cases h)
      (fun q ph x mem => (row.bindings q ph x mem).1) (fun _ h => by cases h) within places along
      (left t more beside (valid more same)) fun e mem => by
        rw [List.map_nil, List.append_nil] at mem
        exact mem
    refine off x (List.mem_append_right _ ?_) ⟨y, there, is⟩
    rw [← isHidden] at mem
    split at mem
    · exact mem
    · cases mem
  have outside : atomicAround fn.body pos = none := by
    cases around : atomicAround fn.body pos with
    | none => rfl
    | some _ => exact absurd (by rw [around]; rfl) atomic
  rw [ite_eq_right atomic] at some_ mine formed_ ⊢
  rw [ite_eq_right atomic]
  have quiet : ∀ q, q = 9 ∨ q = 4 → leavingRootsBy posInfo fn pos phase pos q [] = [] := fun q is =>
    leaving_same stands give low' (by rcases is with rfl | rfl <;> rfl)
      ((level_scope stands block outside low' (by omega)).trans
        (level_scope stands block outside (by unfold leavePhase; omega) (by omega)).symm)
  by_cases joins : startsWhole fn.body = true
  · -- To the join of the calls the activation started.
    rw [ite_eq_left joins] at some_ mine formed_ ⊢
    rw [ite_eq_left joins]
    intro stood
    refine does_slots (s := s) row.plain spare _ inside stood.path fun t more _ beside same => ?_
    rw [mkEdge_here stands (quiet 9 (.inl rfl))]
    refine does_finish (.inl ⟨_, List.mem_singleton.2 rfl, rfl, rfl,
      within.opens (roots := []) (List.append_nil _).symm, done, [], [], [], slotNames fn pos, a, held, {
        acts := (List.append_nil _).symm
        early := fun _ mem => (within.leaves mem).elim
        bound := fun _ mem => by cases mem
        leads := .inl ⟨.inr rfl, rfl⟩
        hidden := fun _ mem => by cases mem
        along
        places
        left := left t more beside (valid more same) }⟩)
  rw [ite_eq_right joins] at some_ mine formed_ ⊢
  rw [ite_eq_right joins]
  obtain ⟨slots, isSlots⟩ : ∃ slots, takenAt (R.params src) (R.source src) name fn.body pi.stmt pos phase = slots :=
    ⟨_, rfl⟩
  obtain ⟨scope, isScope⟩ : ∃ scope, returnScope posInfo fn pi.stmt pos phase [] = scope := ⟨_, rfl⟩
  have split_ : returnScope posInfo fn pi.stmt pos phase slots = slots ++ scope := by
    rw [← isScope]
    rfl
  rw [← named, isSlots, split_,
    owes_same each ⟨name, pos, phase, none⟩ ([], 0) f.readAct] at some_ mine formed_ ⊢
  by_cases owes : ((R.params src).release ⟨name, pos, phase, none⟩ f.readAct (slots ++ scope)).isEmpty = true
  · -- Nothing is released: the activation ends here.
    rw [ite_eq_left owes] at some_ mine formed_ ⊢
    rw [ite_eq_left owes]
    intro stood
    cases values : ownedAll hs with
    | none => exact does_outside fun owner => absurd owner reference_apart
    | some rs =>
      refine does_finish (.inr ⟨rs, rfl, ?_⟩)
      cases gives : exit with
      | none =>
        rw [gives] at some_
        exact absurd rfl some_
      | some x =>
        rw [gives] at mine formed_
        obtain ⟨e, isE⟩ : ∃ e : SymEdge (R.setting src), e = {
            src := ⟨name, pos, phase, none⟩
            k := 0
            dst := ⟨name, pos, phase, none⟩
            passed := []
            acts := done
            call := none
            exit := some x } := ⟨_, rfl⟩
        have mem : e ∈ (some x).toList.map fun x => ({
            src := ⟨name, pos, phase, none⟩
            k := 0
            dst := ⟨name, pos, phase, none⟩
            passed := []
            acts := done
            call := none
            exit := some x } : SymEdge (R.setting src)) := List.mem_singleton.2 isE
        have formed := formed_ e mem [] (by rw [isE]; exact (List.append_nil _).symm)
        have mem' : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
          rw [listed, edges]
          unfold returningEdges
          try dsimp only
          rw [ite_eq_right atomic, ite_eq_right joins, ← named, isSlots, split_,
            owes_same each ⟨name, pos, phase, none⟩ ([], 0) f.readAct, ite_eq_left owes, gives]
          exact mem
        obtain ⟨y, there, at_, val, into⟩ := exit_end (x := x) h accepts reads arms mem' (by rw [isE]) (by rw [isE])
        rw [isE] at into
        refine ended_along h row.laws accepts reads history there at_ into along formed rootless stood.entries params
          fun v holds covers => ?_
        rw [val]
        exact value x rs gives (ownedAll_eq values) v holds covers
  · -- What is in scope is released.
    rw [ite_eq_right owes] at some_ mine formed_ ⊢
    rw [ite_eq_right owes]
    intro stood
    refine does_slots (s := s) row.plain spare _ inside stood.path fun t more path beside same => ?_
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
    rw [isScope] at names stays
    obtain ⟨e, isE⟩ : ∃ e : SymEdge (R.setting src), e = {
        src := ⟨name, pos, phase, none⟩
        k := 0
        dst := { fn := name, pos, phase := 4 }
        passed := []
        acts := done ++ rs.map fun r => Act.write r [] .consumed (ver r)
        owns := [] } := ⟨_, rfl⟩
    rw [← isE] at mine ⊢
    have made : e.acts = done ++ rs.map fun r => Act.write r [] .consumed (ver r) := by rw [isE]
    obtain ⟨b, out, going⟩ := releases_go (aside := slotNames fn pos) (ver := ver) row.writes row.ready row.at_
      row.plain row.formed each rfl isRs ran made (by rw [isE])
      (releases_listed (mine e (List.mem_singleton.2 rfl)) within made) (fun _ mem => (within.leaves mem).elim) along
      places (valid more same) beside absent (fun x mem => off x (List.mem_append_right _ (within_slots x mem)))
      (fun x mem => apart.after path x (List.mem_append_right _ (within_slots x mem))) names stays
      (owned _ _ _ _ _ ran)
    exact does_finish (.inl ⟨e, List.mem_singleton.2 rfl, by rw [isE], by rw [isE], releases_open within made, _, _, _,
      _, _, b, out, going⟩)

end Direct

end FormsProof

end Kernel
