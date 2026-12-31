module

public import Whitefoot.DescribeProof.Forms.PlaceTaken
public import Whitefoot.DescribeProof.Forms.Selection
public import Whitefoot.DescribeProof.Forms.Slots
public import Whitefoot.DescribeProof.RootTypes.Edges
public import Whitefoot.DescribeProof.RootTypes.Fuel

/-!
# The edges and the row of a match (part L8, #2122)

A match has an edge for every arm or for none. The edge of an arm says what its
pattern says of the scrutinee's value, reads the payloads the arm binds and
declares its binders (`armedSteps`, `armed_at`). The row dispatches on the value
and writes the binders of the arm it enters (`dispatched`, `armWrites`). Both go
on at the arm's own point, or at a phase of its edge where the arm's block runs
no statement; the binders are in scope there (`arm_quiet`), so no root leaves on
the way (`does_goOn_with`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-! ## The way to an arm -/

section Way

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {acc : List RowEvent}

/-- No root leaves scope where a test's row goes on, whether it went there at
once or to the phase of its edge: neither the bindings the edge establishes nor
those `taken` that leave with the statement's slot. -/
theorem target_quiet_established {fn : SourceFn} {pos : SPos} {stmt : Tree} {phase i : Nat}
    {established taken : List String} {target : Option Arrival} {q : Arrival}
    (quiet : leavingRootsBy posInfo fn pos phase pos (leavePhase i) established = [])
    (h : testTarget posInfo fn pos phase (established ++ taken) stmt i target = some q) :
    leavingRootsBy posInfo fn pos phase q.1.1 q.1.2 established = [] := by
  unfold testTarget at h
  obtain ⟨t, _, eq⟩ := Option.map_eq_some_iff.1 h
  dsimp only at eq
  split at eq
  · rename_i goes
    rw [← eq]
    have empty := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 goes).1
    rw [leaving_append] at empty
    obtain ⟨first, rest⟩ := List.append_eq_nil_iff.1 empty
    have rest' := leaving_append fn pos phase (throughCompletion fn.body pos phase t).1.1
      (throughCompletion fn.body pos phase t).1.2 taken []
    rw [List.append_nil, rest] at rest'
    have last := (List.append_eq_nil_iff.1 rest'.symm).2
    have whole := leaving_append fn pos phase (throughCompletion fn.body pos phase t).1.1
      (throughCompletion fn.body pos phase t).1.2 established []
    rw [List.append_nil, first, last] at whole
    exact whole
  · rw [← eq]
    exact quiet

/-- The end of a test's row whose edge establishes bindings and ends the roots
`extra`, which only the acts have. The row's store `t` is the arrival's but for
the bindings `aside`. -/
theorem does_goOn_from {origin : Option (ArrivalAt (R.setting src))}
    {r : StrandReach} {Site : Prop} {fn : SourceFn} {P : SourcePt} {stmt : Tree} {k i : Nat}
    {established taken extra aside : List String} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store}
    (stays : leavesAtomic fn.body P.pos P.pos (leavePhase i) = false)
    (quiet : leavingRootsBy posInfo fn P.pos P.phase P.pos (leavePhase i) established = [])
    (within : Within done) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (only : ∀ x ∈ extra, ActsOnly x)
    (bound : ∀ x ∈ extra, referentBinding x = none)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a extra aside [])
    (made : ∀ e ∈ mkEdge fn P established k (testTarget posInfo fn P.pos P.phase (established ++ taken) stmt i target)
      (done ++ extra.map Act.leave) none owns, e ∈ es) :
    Does r (WentCut R src m prior s f st0 inputs origin r es done [] extra) Site
      (goOn P (testTarget posInfo fn P.pos P.phase (established ++ taken) stmt i target)) t acc := by
  cases h : testTarget posInfo fn P.pos P.phase (established ++ taken) stmt i target with
  | none => exact does_outside fun owner => absurd owner normalExit_apart
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    have fixed := target_through stays h
    have empty := target_quiet_established quiet h
    rw [h] at made
    let e : SymEdge (R.setting src) :=
      { src := P, k, dst := { fn := P.fn, pos, phase }, passed,
        acts := done ++ extra.map Act.leave ++
          (leavingRootsBy posInfo fn P.pos P.phase pos phase established).map Act.leave, owns }
    have acts : e.acts = done ++ (extra ++ []).map Act.leave := by
      show done ++ extra.map Act.leave ++
        (leavingRootsBy posInfo fn P.pos P.phase pos phase established).map Act.leave = _
      simp only [empty, List.append_nil, List.map_nil]
    refine does_finish ⟨e, made e ?_, rfl, rfl, within.opens acts, [], [], aside, a, held, fun _ => rfl, {
      along, places, only
      acts := ⟨_, acts, .refl _⟩
      ordered := acts
      early := fun _ mem => (within.leaves mem).elim
      leaves := fun _ root _ eq => (within.leaves (root := root) (by rw [eq]; simp)).elim
      bound := fun x mem => bound x (by rwa [List.append_nil] at mem)
      extras := fun x mem => .inl (only x mem)
      leads := .inl ⟨.inl rfl, rfl⟩
      hidden := fun _ h => by cases h
      left }⟩
    unfold mkEdge
    rw [Option.map_some, fixed]
    exact List.mem_singleton.2 rfl

/-- For the point rule the arm's action prefix is internal to the row. -/
theorem does_goOn_with {r : StrandReach} {Site : Prop} {fn : SourceFn} {P : SourcePt} {stmt : Tree} {k i : Nat}
    {established taken extra aside : List String} {target : Option Arrival} {owns : List (String × String)}
    {es : List (SymEdge (R.setting src))} {t : Store}
    (stays : leavesAtomic fn.body P.pos P.pos (leavePhase i) = false)
    (quiet : leavingRootsBy posInfo fn P.pos P.phase P.pos (leavePhase i) established = [])
    (within : Within done) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (along : Along R src m prior s f st0 inputs done a held) (only : ∀ x ∈ extra, ActsOnly x)
    (bound : ∀ x ∈ extra, referentBinding x = none)
    (left : RowLeaves m s f.readAct acc t (st0.applyAll done) a extra aside [])
    (made : ∀ e ∈ mkEdge fn P established k (testTarget posInfo fn P.pos P.phase (established ++ taken) stmt i target)
      (done ++ extra.map Act.leave) none owns, e ∈ es) :
    Does r (Went R src m prior s f st0 inputs r es) Site
      (goOn P (testTarget posInfo fn P.pos P.phase (established ++ taken) stmt i target)) t acc := by
  exact forget_cut (does_goOn_from (origin := none) (P := P) (k := k) (i := i) (owns := owns)
    (taken := taken) (stmt := stmt) (target := target) stays quiet within places along only bound left made)

end Way

/-- The point of an arm's edge has the arm's binders in scope beside the
bindings of the statement. -/
theorem arm_quiet {fn : SourceFn} {pos : SPos} {s0 : Tree} (stands : stmtAt fn.body pos = some s0)
    (loops : s0.stmt.prod ≠ "for_stmt") {phase k : Nat}
    (quiet : leavingRootsBy posInfo fn pos phase pos (leavePhase k) [] = []) :
    leavingRootsBy posInfo fn pos phase pos (leavePhase k) ((boundIn s0.stmt k (pos ++ [k])).map (·.2)) = [] := by
  obtain ⟨pi, info, stmt⟩ : ∃ pi, posInfo fn pos = some pi ∧ pi.stmt = s0.stmt := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl⟩
  have whole := leaving_append fn pos phase pos (leavePhase k) ((boundIn s0.stmt k (pos ++ [k])).map (·.2)) []
  rw [List.append_nil, quiet, List.append_nil] at whole
  rw [whole]
  refine List.filter_eq_nil_iff.2 fun x mem => ?_
  have far : ¬ (leavePhase k == 0) = true := by
    intro eq
    have eq := eq_of_beq eq
    unfold leavePhase at eq
    omega
  have late : leavePhase 0 ≤ leavePhase k := by
    unfold leavePhase
    omega
  have index : leavePhase k - leavePhase 0 = k := by
    unfold leavePhase
    omega
  have there : x ∈ leavingScope fn pos (leavePhase k) := by
    unfold leavingScope
    rw [ite_eq_right far]
    unfold pointScopeBy
    rw [ite_eq_left late, info]
    dsimp only
    rw [ite_eq_right (show ¬ (pi.stmt.prod == "for_stmt") = true by
      rw [stmt]
      exact fun is => loops (eq_of_beq is)), index, stmt]
    exact List.mem_append_left _ mem
  simp [there]

/-! ## Stops that are no operation's -/

section Nowhere

variable {P : Type} {r : StrandReach} {Post : Store → List RowEvent → Control P → Prop} {Site : Prop}

/-- A row that writes and then has no way on. -/
theorem does_writes_nowhere {next : Row P} (none_ : ∀ t acc, Does r Post Site next t acc) :
    ∀ (ws : List (Place × Held)) (t : Store) (acc : List RowEvent), Does r Post Site (writeAll ws next) t acc
  | [], t, acc => none_ t acc
  | (p, h) :: ws, t, acc => by
    have unowned : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → Site := by
      intro why eq owner
      rw [← eq, ownership_owns.2.2.2] at owner
      cases owner
    show Does r Post Site (.write p h (writeAll ws next)) t acc
    cases hd : ({ kind := .write, place := p.redirectBy r.redirect } : Access).defined t r.writeHolding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, hd] at eq
      · cases eq
      · exact unowned why (RowResult.stuck.inj eq)
    | true =>
      cases hp : t.put (p.redirectBy r.redirect) (some h) with
      | none =>
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, hd, hp] at eq
        · cases eq
        · exact unowned why (RowResult.stuck.inj eq)
      | some u =>
        have rest := does_writes_nowhere none_ ws u
          (acc ++ RowEvent.ofWrite { kind := .write, place := p.redirectBy r.redirect } (p.redirectBy r.redirect) h)
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, hd, hp] at eq
        · exact rest.1 t' events c eq
        · exact rest.2 why eq

/-- A row that takes a value and does what is asked with it from any store. -/
theorem does_taking_any (plain : r.redirect = []) {moved : Bool} {p : Place} {k : Held → Row P} {h : Held} {t : Store}
    {acc : List RowEvent} (got : t.get? p = some h) (rest : ∀ t acc, Does r Post Site (k h) t acc) :
    Does r Post Site (taking moved p k) t acc := by
  have same : p.redirectBy r.redirect = p := by rw [plain]; rfl
  cases moved with
  | true =>
    cases hd : ({ kind := .consume, place := p } : Access).defined t r.writeHolding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [taking, execRow, same, hd] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq] at owner
        exact absurd owner consume_reason
    | true =>
      cases hp : t.put p none with
      | none =>
        refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;>
          simp only [taking, execRow, same, hd, got, hp] at eq
        · cases eq
        · rw [← RowResult.stuck.inj eq] at owner
          exact absurd owner consume_reason
      | some u =>
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [taking, execRow, same, hd, got, hp] at eq
        · exact (rest _ _).1 t' events c eq
        · exact (rest _ _).2 why eq
  | false =>
    cases hd : ({ kind := .read, place := p } : Access).defined t r.holding with
    | false =>
      refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [taking, execRow, same, hd] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq, read_owned] at owner
        cases owner
    | true =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [taking, execRow, same, hd, got] at eq
      · exact (rest _ _).1 t' events c eq
      · exact (rest _ _).2 why eq

end Nowhere

/-- A selection that finds no arm stops for no reason of an operation's. -/
theorem selected_error {prm : RowParams} {src : Source} {arms : List Tree} {v : Owned} {why : String}
    (none_ : selectArm prm src arms v = .error why) : stuckOwner why ≠ some .operations := by
  unfold selectArm at none_
  dsimp only at none_
  split at none_
  · rename_i r hit
    subst none_
    obtain ⟨⟨i, a⟩, _, eq⟩ := List.exists_of_findSome?_eq_some hit
    dsimp only at eq
    repeat' split at eq
    all_goals cases eq
    all_goals decide +kernel
  · split at none_
    · cases none_
    · cases none_
      decide +kernel

/-! ## The edges -/

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}

/-- What the edge of the arm `a`, the `k`th, adds after the acts of the
scrutinee, and the roots it establishes. -/
def armStep (s : Tree) (pos : SPos) (nm : String → String) (after : List (Act σ)) (v : String)
    (m : Option (Matched σ)) (pats : List ArmPattern) (x : Tree × Nat) : Option (List (Act σ) × List String) :=
  match m, armBinders x.1 with
  | none, _ :: _ => none
  | none, [] => some (.arm v pats x.2 (nm s!"arm {x.2}") :: after, [])
  | some m, _ => (bindPayloads m (fun tag => nm s!"arm {x.2} {tag}") (pos ++ [x.2]) x.1 after).map fun binds =>
    (.arm v pats x.2 (nm s!"arm {x.2}") :: binds, (boundIn s x.2 (pos ++ [x.2])).map (·.2))

/-- What each arm's edge adds once the scrutinee's value `v` is in the state,
with the roots it establishes, as `stmtEdges` makes them. -/
def armedSteps (prm : RowParams) (src : Source) (s : Tree) (pos : SPos) (nm : String → String) (after : List (Act σ))
    (v : String) (m : Option (Matched σ)) : List (List (Act σ) × List String) :=
  (((armsOf s).mapM (patternOf prm src)).bind fun pats =>
    (armsOf s).zipIdx.mapM (armStep s pos nm after v m pats)).getD []

/-- The edges of a match, each with the acts `acts` before what its arm adds.
At phase 1 the names `taken` leave with the statement's slot. -/
def armedEdges (fn : SourceFn) (P : SourcePt) (s : Tree) (taken : List String) (next : Option Arrival)
    (acts : List (Act σ)) (steps : List (List (Act σ) × List String)) : List (SymEdge σ) :=
  steps.zipIdx.flatMap fun ((steps, established), k) =>
    mkEdge fn P established k
      (testTarget posInfo fn P.pos P.phase (established ++ taken) s k (testEdge fn.body P.pos s next k))
      (acts ++ steps) none []

/-- An entry of an arm: the field and its binder, with the act that takes the
payload and the declaration of the binder. -/
def BindsPayload (m : Matched σ) (nm : String → String) (blk : SPos) (variant : String)
    (z : (String × String) × Act σ × Act σ) : Prop :=
  m.payload (nm s!"payload {z.1.2}") variant z.1.1 = some z.2.1 ∧
    z.2.2 = .declare z.1.2 (binderName z.1.2 blk) (nm s!"payload {z.1.2}") (nm s!"version {z.1.2}")

/-- What the edge of the arm `a`, the `k`th, adds, and the roots it
establishes. -/
structure ArmAdds (s : Tree) (pos : SPos) (nm : String → String) (after : List (Act σ)) (v : String)
    (m : Option (Matched σ)) (pats : List ArmPattern) (a : Tree) (k : Nat) (hold drop : List (Act σ))
    (zs : List ((String × String) × Act σ × Act σ)) (x : List (Act σ) × List String) : Prop where
  steps : x.1 = .arm v pats k (nm s!"arm {k}") :: (hold ++ zs.map (·.2.1) ++ after ++ zs.map (·.2.2) ++ drop)
  binders : armBinders a = zs.map Prod.fst
  established : x.2 = (boundIn s k (pos ++ [k])).map (·.2)
  bare : zs = [] → hold = [] ∧ drop = []
  binds : zs ≠ [] → ∃ (m' : Matched σ) (t : Tok) (rest : List Tree), m = some m' ∧ a.kids = .leaf t :: rest ∧
    hold = m'.hold ∧ drop = m'.drop ∧
      ∀ z ∈ zs, BindsPayload m' (fun tag => nm s!"arm {k} {tag}") (pos ++ [k]) t.text z

theorem boundIn_bare {s a : Tree} {k : Nat} {blk : SPos} (self : s.stmt = s) (loops : s.prod ≠ "for_stmt")
    (holds : s.prod ≠ "atomic_stmt") (at_ : (armsOf s)[k]? = some a) (none_ : armBinders a = []) :
    boundIn s k blk = [] := by
  unfold boundIn bindsIn
  dsimp only
  rw [self, ite_eq_right (fun is => loops (eq_of_beq is)), ite_eq_right (fun is => holds (eq_of_beq is)), at_]
  simp [none_]

/-- An arm with a pattern begins with the pattern's token. -/
theorem pattern_kids {a : Tree} {p : ArmPattern} (pattern : patternOf prm src a = some p) :
    ∃ t rest, a.kids = .leaf t :: rest := by
  unfold patternOf at pattern
  split at pattern
  · next t rest kids => exact ⟨t, rest, kids⟩
  · cases pattern

/-- The payloads an arm binds, read and declared around the acts `after`. -/
theorem bound_payloads {m : Matched σ} {nm : String → String} {blk : SPos} {a : Tree} {after binds : List (Act σ)}
    {p : ArmPattern} (pattern : patternOf prm src a = some p) (made : bindPayloads m nm blk a after = some binds) :
    ∃ hold drop zs, binds = hold ++ zs.map (·.2.1) ++ after ++ zs.map (·.2.2) ++ drop ∧
      armBinders a = zs.map Prod.fst ∧ (zs = [] → hold = [] ∧ drop = []) ∧
      (zs ≠ [] → ∃ (t : Tok) (rest : List Tree), a.kids = .leaf t :: rest ∧ hold = m.hold ∧ drop = m.drop ∧
        ∀ z ∈ zs, BindsPayload m nm blk t.text z) := by
  obtain ⟨t, rest, kids⟩ := pattern_kids pattern
  cases bound : armBinders a with
  | nil =>
    unfold bindPayloads at made
    rw [kids, bound] at made
    have made : some after = some binds := made
    cases made
    exact ⟨[], [], [], by simp, rfl, fun _ => ⟨rfl, rfl⟩, fun ne => absurd rfl ne⟩
  | cons b bs =>
    unfold bindPayloads at made
    rw [kids, bound] at made
    obtain ⟨takes, all_, made⟩ := Option.bind_eq_some_iff.1 made
    have made : some (m.hold ++ takes.map (·.1) ++ after ++ takes.map (·.2) ++ m.drop) = some binds := made
    cases made
    obtain ⟨zs, fields, rfl, each⟩ := mapM_zip all_
    refine ⟨m.hold, m.drop, zs, by rw [List.map_map, List.map_map]; rfl, fields, fun nil => ?_, fun _ =>
      ⟨t, rest, kids, rfl, rfl, fun z mem => ?_⟩⟩
    · rw [nil] at fields
      cases fields
    · obtain ⟨⟨g, x⟩, act, decl⟩ := z
      obtain ⟨take, pay, eq⟩ := Option.bind_eq_some_iff.1 (each _ mem)
      have eq := Prod.mk.inj (Option.some.inj eq)
      exact ⟨pay.trans (congrArg some eq.1), eq.2.symm⟩

/-- Each edge of a match is an arm's, and each arm has one. -/
theorem armed_at {s : Tree} {pos : SPos} {nm : String → String} {after : List (Act σ)} {v : String}
    {m : Option (Matched σ)} (self : s.stmt = s) (loops : s.prod ≠ "for_stmt") (holds : s.prod ≠ "atomic_stmt")
    (some_ : armedSteps prm src s pos nm after v m ≠ []) :
    ∃ pats, (armsOf s).mapM (patternOf prm src) = some pats ∧
      (∀ (k : Nat) (a : Tree), (armsOf s)[k]? = some a → ∃ x, (armedSteps prm src s pos nm after v m)[k]? = some x) ∧
      ∀ (k : Nat) (x : _), (armedSteps prm src s pos nm after v m)[k]? = some x → ∃ (a : Tree), ∃ hold drop zs,
        (armsOf s)[k]? = some a ∧ ArmAdds s pos nm after v m pats a k hold drop zs x := by
  generalize is : armedSteps prm src s pos nm after v m = l at some_ ⊢
  unfold armedSteps at is
  cases patterns : (armsOf s).mapM (patternOf prm src) with
  | none =>
    rw [patterns] at is
    exact absurd is.symm some_
  | some pats =>
    rw [patterns, Option.bind_some] at is
    cases all_ : (armsOf s).zipIdx.mapM (armStep s pos nm after v m pats) with
    | none =>
      rw [all_] at is
      exact absurd is.symm some_
    | some l' =>
      rw [all_, Option.getD_some] at is
      subst is
      have index : ∀ k : Nat, (armsOf s).zipIdx[k]? = ((armsOf s)[k]?).map fun a => (a, k) := by simp
      refine ⟨pats, rfl, fun k a at_ => ?_, fun k x at_ => ?_⟩
      · obtain ⟨y, there, _⟩ := (mapM_at all_ k).1 (a, k) (by rw [index, at_]; rfl)
        exact ⟨y, there⟩
      · obtain ⟨⟨a, k'⟩, there, gives⟩ := (mapM_at all_ k).2 x at_
        rw [index] at there
        obtain ⟨a', found, eq⟩ := Option.map_eq_some_iff.1 there
        cases eq
        obtain ⟨p, _, pattern⟩ := (mapM_at patterns k).1 a found
        unfold armStep at gives
        cases m with
        | none =>
          cases bound : armBinders a with
          | cons _ _ =>
            simp only [bound] at gives
            cases gives
          | nil =>
            simp only [bound, Option.some.injEq] at gives
            subst gives
            refine ⟨a, [], [], [], found, ⟨by simp, bound, ?_, fun _ => ⟨rfl, rfl⟩, fun ne => absurd rfl ne⟩⟩
            rw [boundIn_bare self loops holds found bound]
            rfl
        | some m' =>
          obtain ⟨binds, made, eq⟩ := Option.map_eq_some_iff.1 gives
          subst eq
          obtain ⟨hold, drop, zs, eq, bound, bare, each⟩ := bound_payloads pattern made
          subst eq
          refine ⟨a, hold, drop, zs, found, ⟨rfl, bound, rfl, bare, fun ne => ?_⟩⟩
          obtain ⟨t, rest, kids, h, d, each⟩ := each ne
          exact ⟨m', t, rest, rfl, kids, h, d, each⟩

/-- The edges of a match on an expression, or none where it has no acts. -/
theorem matched_edges {fn : SourceFn} {name : String} {pos : SPos} {caller : Option SiteCaller} {s : Tree} {rd : ActReads σ}
    {fuel : Nat} (test : (testKind? s).getD s.prod = "match_stmt") {c : Tree}
    (expr : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some c)
    (declared : declaredCall? prm sp src fn.name c = none) :
    stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel = [] ∨
      ∃ acts v, exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {"scrutinee"}" (dispatchedExpr c) = some (acts, v) ∧
        ∀ after, after = (acts.drop (acts.length - 1)).filter RootTypes.writesRoot →
        stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel =
          armedEdges fn ⟨name, pos, 0, caller⟩ s [] (followingWith fn.body pos) (acts.take (acts.length - after.length))
            (armedSteps prm src s pos (fun tag => s!"{pos}.{0} {tag}") after v
              (matchedOf rd sp.refOf fuel (binderName "%scrutinee" pos) v c)) := by
  cases gives : exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {"scrutinee"}" (dispatchedExpr c) with
  | none =>
    left
    simp only [stmtEdges, early0, test, expr, declared, gives, ↓reduceIte]
  | some found =>
    obtain ⟨acts, v⟩ := found
    refine .inr ⟨acts, v, rfl, fun after eq => ?_⟩
    subst eq
    simp only [stmtEdges, early0, test, expr, declared, gives, ↓reduceIte]
    rfl

end Edges

/-! ## The row -/

/-- The binders the row writes for the arm it enters: the payloads themselves,
or, for a value that stays at `through`, references to them. -/
def armWrites (prm : RowParams) (src : Source) (act : ActId) (pos : SPos) (k : Nat) (arm : Option Tree)
    (through : Option KeyedPlace) (v : Owned) : List (Place × Held) :=
  match arm, (arm.bind fun a => firstLeaf? a.kids) with
  | some a, some _ =>
    match prm.arm src a with
    | some (_, fields) =>
      (armBinders a).filterMap fun (fld, b) =>
        (fields.findIdx? (· == fld)).bind fun i =>
          ((partsOf v)[i]?.bind id).map fun pv =>
            (Place.binding act (binderName b (pos ++ [k])), match through with
              | some q => (q.below [i]).borrowed
              | none => Held.owned pv)
    | _ => []
  | _, _ => []

/-- An arm without binders has nothing written. -/
theorem armWrites_bare {prm : RowParams} {src : Source} {act : ActId} {pos : SPos} {k : Nat} {a : Tree}
    {through : Option KeyedPlace} {v : Owned} (none_ : armBinders a = []) :
    armWrites prm src act pos k (some a) through v = [] := by
  simp only [armWrites, Option.bind_some]
  cases firstLeaf? a.kids <;> simp [none_] <;> split <;> rfl

/-- An arm of a value the row holds has each payload written to its binder. -/
theorem armWrites_held {prm : RowParams} {src : Source} {act : ActId} {pos : SPos} {k : Nat} {a : Tree} {t : Tok}
    {rest : List Tree} {tag : Nat} {fields : List String} {v : Owned} (kids : a.kids = .leaf t :: rest)
    (arm : prm.arm src a = some (tag, fields)) :
    armWrites prm src act pos k (some a) none v = (armBinders a).filterMap fun x =>
      (fields.findIdx? (· == x.1)).bind fun i =>
        ((partsOf v)[i]?.bind id).map fun u => (Place.binding act (binderName x.2 (pos ++ [k])), Held.owned u) := by
  simp only [armWrites, Option.bind_some, kids, firstLeaf?, arm]

/-- What the row of the match `s` does with its scrutinee's value. -/
def dispatched (prm : RowParams) (src : Source) (act : ActId) (fn : SourceFn) (P : SourcePt) (s : Tree)
    (taken : List String) (next : Option Arrival) (through : Option KeyedPlace) (h : Held) : Row SourcePt :=
  match h with
  | .owned v =>
    match selectArm prm src (armsOf s) v with
    | .error why => .outside why
    | .ok k =>
      writeAll (armWrites prm src act P.pos k (armsOf s)[k]? through v)
        (goOn P (testTarget posInfo fn P.pos P.phase ((boundIn s k (P.pos ++ [k])).map (·.2) ++ taken) s k
          (testEdge fn.body P.pos s next k)))
  | _ => .outside "a scrutinee that is a reference its expression does not form"

/-- Dispatch writes the selected arm's payloads before entering its target. -/
theorem dispatched_arm {prm : RowParams} {src : Source} {act : ActId} {fn : SourceFn}
    {P : SourcePt} {stmt arm : Tree} {taken established : List String} {next : Option Arrival}
    {through : Option KeyedPlace} {v : Owned} {k : Nat}
    (sel : selectArm prm src (armsOf stmt) v = .ok k) (atArm : (armsOf stmt)[k]? = some arm)
    (est : established = (boundIn stmt k (P.pos ++ [k])).map (·.2)) :
    dispatched prm src act fn P stmt taken next through (.owned v) =
      writeAll (armWrites prm src act P.pos k (some arm) through v)
        (goOn P (testTarget posInfo fn P.pos P.phase (established ++ taken) stmt k
          (testEdge fn.body P.pos stmt next k))) := by
  unfold dispatched
  simp only [sel, atArm, est]

section Row

variable {prm : RowParams} {src : Source} {act : ActId} {fn : SourceFn} {pi : PosInfo} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {c : Tree}

/-- The row of a match on an expression that ends no row. -/
theorem match_row (kind : pi.stmt.prod = "match_stmt") (expr : pi.stmt.kids.find? (·.prod == "expr") = some c)
    (direct : scrutineeThrough? c = none) (call : callOf prm src c = none) (object : objectOf prm src c = none)
    (library : instanceOf? prm src name none c = none) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel c
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none) := by
  simp only [stmtRow, early0, kind, expr, direct, call, object, library, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true,
    ↓reduceIte] <;> rfl

/-- The row of a match on a measure read through a reference, whose value it
takes as an expression's. -/
theorem measured_match_row (kind : pi.stmt.prod = "match_stmt")
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some c) {p : Tree} (through : scrutineeThrough? c = some p)
    (measured : (measured? prm src p).isSome = true) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel (dispatchedExpr c)
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none) := by
  simp only [stmtRow, early0, kind, expr, through, measured, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true,
    ↓reduceIte] <;> rfl

/-- The row of a binding whose initializer is such a match. -/
theorem measured_value_match_row (kind : pi.stmt.prod = "let_stmt") (bound : formOf pi.stmt = none) {w : Tree}
    (form : valueForm? pi.stmt = some w) (test : w.prod = "value_match")
    (expr : w.kids.find? (·.prod == "expr") = some c) {p : Tree} (through : scrutineeThrough? c = some p)
    (measured : (measured? prm src p).isSome = true) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel (dispatchedExpr c)
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none) := by
  have other : ("value_match" == "value_if") = false := by decide
  simp only [stmtRow, early0, kind, bound, form, test, other, expr, through, measured, BEq.rfl, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- The row of a match on a value read where a reference names it. -/
theorem through_match_row (kind : pi.stmt.prod = "match_stmt")
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some c) {p : Tree} (through : scrutineeThrough? c = some p)
    (measured : (measured? prm src p).isSome = false) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withPlace prm src act pi.scope pi.fuel p fun q => .read q.place
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next (some q)) := by
  simp only [stmtRow, early0, kind, expr, through, measured, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true,
    ↓reduceIte] <;> rfl

/-- The row of a binding whose initializer is such a match. -/
theorem through_value_match_row (kind : pi.stmt.prod = "let_stmt") (bound : formOf pi.stmt = none) {w : Tree}
    (form : valueForm? pi.stmt = some w) (test : w.prod = "value_match")
    (expr : w.kids.find? (·.prod == "expr") = some c) {p : Tree} (through : scrutineeThrough? c = some p)
    (measured : (measured? prm src p).isSome = false) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withPlace prm src act pi.scope pi.fuel p fun q => .read q.place
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next (some q)) := by
  have other : ("value_match" == "value_if") = false := by decide
  simp only [stmtRow, early0, kind, bound, form, test, other, expr, through, measured, BEq.rfl, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- The row of a binding whose initializer is a match on an expression that ends no row. -/
theorem value_match_row (kind : pi.stmt.prod = "let_stmt") (bound : formOf pi.stmt = none) {w : Tree}
    (form : valueForm? pi.stmt = some w) (test : w.prod = "value_match")
    (expr : w.kids.find? (·.prod == "expr") = some c)
    (direct : scrutineeThrough? c = none) (call : callOf prm src c = none) (object : objectOf prm src c = none)
    (library : instanceOf? prm src name none c = none) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel c
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none) := by
  have other : ("value_match" == "value_if") = false := by decide
  simp only [stmtRow, early0, kind, bound, form, test, other, expr, direct, call, object, library, BEq.rfl,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] <;> rfl

end Row

end FormsProof

end Kernel
