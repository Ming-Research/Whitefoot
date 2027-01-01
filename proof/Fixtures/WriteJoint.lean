import Fixtures.WriteOrigins
import Whitefoot.CallProof.WriteJoint
import Whitefoot.ConcurrencyProof.JoinSegments

/-! # The joint application on the recorded calls [PAR-1, PAR-2]

Each finite check below is proved to give the premise it stands for.
The declaration readers and the race-free launch stay hypotheses. The
checks run on the schedules of `afterLoop` and of its variant whose
callee writes twice. -/

namespace MemberProbe.CopyCases

open Kernel Kernel.CallProof DerivedSites

/-- The parameter and the operand of a declared write of the call at a position. -/
def callTargetAt (c : MemberCtx) (pos : SPos) (number j h : Nat) : Option (String × Option ResolvedPlace) :=
  match c.stmt? pos with
  | some (.node prod [.node inner kids, .leaf _]) =>
    if prod = "expr_stmt" ∧ inner = "call" then
      match resolveCall c.prm c.src (.node "call" kids) with
      | .function fn =>
        match c.src.fn? fn with
        | none => none
        | some g =>
          match c.src.fnDecl? fn with
          | none => none
          | some d =>
            match (rowEntries d)[number]? with
            | none => none
            | some e =>
              match g.params[j]? with
              | none => none
              | some param =>
                match (callArgs kids)[j]? with
                | none => none
                | some (label, arg) =>
                  if e.writes = true ∧ e.below = false ∧ ((namedArgs g kids).map (·.1)).Nodup ∧
                      label.getD param = e.param then
                    ((c.referredPlaces pos true arg)[h]?).map fun q => (e.param, q)
                  else none
      | _ => none
    else none
  | _ => none

theorem callTargetAt_sound {c : MemberCtx} {pos : SPos} {number j h : Nat} {param : String}
    {q : Option ResolvedPlace} (found : callTargetAt c pos number j h = some (param, q)) :
    ∃ stmt, c.stmt? pos = some stmt ∧ WriteSyntax c pos stmt (.passed param) q := by
  unfold callTargetAt at found
  split at found
  · rename_i prod inner kids semi stmt
    split at found
    · rename_i names
      obtain ⟨rfl, rfl⟩ := names
      split at found
      · rename_i fn resolve
        split at found
        · cases found
        rename_i g source
        split at found
        · cases found
        rename_i d decl
        split at found
        · cases found
        rename_i e selected
        split at found
        · cases found
        rename_i param formal
        split at found
        · cases found
        rename_i label arg actual
        split at found
        · rename_i ok
          obtain ⟨q', operand, same⟩ := Option.map_eq_some_iff.mp found
          cases same
          exact ⟨_, stmt, .ordinary resolve source decl selected ok.1 ok.2.1 ok.2.2.1 formal actual
            ok.2.2.2 operand⟩
        · cases found
      · cases found
    · cases found
  · cases found

/-- The place a key without offsets selects at the launch. -/
def selectsPlace (c : Started SiteCode) (m : Machine SourcePt) (g : Frame SourcePt)
    (key : SitePlace) (dest : Place) : Bool :=
  !inAtomicBody c.code.base.source g.point &&
    match key.loc.duringCall with
    | .cover .. => false
    | .path p =>
      p.heldAt siteCells (fun _ => 0) (launchStore m g) g.act &&
        (concretize siteCells (fun _ => 0) (launchStore m g) g.act p).any fun sel =>
          sel.reach.any fun base =>
            decide (base.renamed (swapOwner g.act (homeIn g.point.inside g.act)) = dest)

theorem selectsPlace_sound {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {key : SitePlace} {dest : Place}
    (ok : selectsPlace c m g key dest = true) :
    ∃ sel base, (siteReading c env).Stands m g (fun _ => 0) key.loc.duringCall ∧
      key.loc.duringCall.select siteCells (fun _ => 0) (siteLaunchStore c env m g) g.act
        ((siteReading c env).targets m g) = some sel ∧ base ∈ sel.reach ∧
      base.renamed (swapOwner g.act (homeIn g.point.inside g.act)) = dest := by
  obtain ⟨plain, chosen⟩ := Bool.and_eq_true_iff.mp ok
  have outsideBody : inAtomicBody c.code.base.source g.point = false := by simpa using plain
  have store : siteLaunchStore c env m g = launchStore m g := by
    change siteStore c.code.base.source _ m g = _
    simp [siteStore, outsideBody]
  cases loc : key.loc.duringCall with
  | cover => simp [loc] at chosen
  | path p =>
    rw [loc] at chosen
    obtain ⟨held, hit⟩ := Bool.and_eq_true_iff.mp chosen
    cases result : concretize siteCells (fun _ => 0) (launchStore m g) g.act p with
    | none => simp [result] at hit
    | some sel =>
      rw [result] at hit
      obtain ⟨base, reach, eq⟩ := List.any_eq_true.mp hit
      refine ⟨sel, base, ⟨?_, rfl⟩, ?_, reach, of_decide_eq_true eq⟩
      · change p.heldAt siteCells _ (siteLaunchStore c env m g) g.act = true
        rw [store]
        exact held
      · rw [store]
        exact result

/-- The test holds of every covering write of the interval. -/
def eachCover (ms : Nat → Machine SourcePt) (j t n : Nat) (a : Access)
    (test : Nat → Nat → StrandId → Access → Bool) : Bool :=
  (List.range (t + 1)).all fun i =>
    if j < i then
      (stepAccesses (ms i) (ms (i + 1))).zipIdx.all fun e =>
        if e.1.2.writes && e.1.2.place.covers a.place && (decide (i < t) || decide (e.2 ≤ n)) then
          test i e.2 e.1.1 e.1.2
        else true
    else true

theorem eachCover_sound {ms : Nat → Machine SourcePt} {d j t n u m : Nat} {y z : StrandId}
    {v : ActId} {a b : Access} {test : Nat → Nat → StrandId → Access → Bool}
    (ok : eachCover ms j t n a test = true) (start : j ≤ d)
    (hit : CoveringWrite ms d t n y a u m z v b) : test u m z b = true := by
  have after := hit.after
  have within := hit.within
  have entry := List.all_eq_true.mp ok u (List.mem_range.mpr (by omega))
  rw [ite_eq_left (show j < u by omega)] at entry
  have mem : ((z, b), m) ∈ (stepAccesses (ms u) (ms (u + 1))).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr hit.made.listed
  have pass := List.all_eq_true.mp entry _ mem
  have inTime : (decide (u < t) || decide (m ≤ n)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  simpa only [hit.write, hit.cover, inTime, Bool.and_self, ite_true] using pass

/-- Everything the application reads of one write of the launched call.
The operand and its declaration are found by `callTargetAt`, and every
covering occurrence is made inside the call through its parameter. -/
def applies (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (j t n : Nat)
    (g : Frame SourcePt) (y : StrandId) (k : MemberKey) (x : ActId) (a : Access)
    (w : MemberAt) (ctx : MemberCtx) (pos : SPos) (q : ResolvedPlace) (owner : ActId)
    (name source param : String) (fuel : Nat) : Bool :=
  let key := ctx.name pos q
  (checkWriters ms j t n y a && indexedWrite ms t n y x a &&
    eachCover ms j t n a (fun u m z b => decide (b.place = a.place) &&
      performedBy c ms g ctx.f.name pos u m z b (.passed param)) && decide (a.kind = .write)) &&
  (decide (a.place = Place.binding owner name) && !name.startsWith copyPrefix &&
    c.code.hasMember w && (List.range (t + 1)).all fun i => decide (owner ∈ (ms i).store.acts)) &&
  (decide ((c.code.launchView g.point).member k.index = ctx.view) &&
    decide (ctx.member.positions ctx.f = [pos]) && decide (q.place.root = .binding source) &&
    !ctx.inner.contains source && (ctx.cellOf q).isNone) &&
  (key.offsets.isEmpty && selectsPlace c (ms j) g key a.place &&
    (visitUntil c env y key fuel (ms (j + 1)) (seenAt y key.fn key.offsets (ms (j + 1)) [])).isSome)

section
variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey} {x : ActId} {a : Access}

/-- The launch of the recorded run is the birth the visit starts from. -/
theorem launch_starts (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k) :
    MemberStarts c env (ms j) g k.index y (ms (j + 1)) := by
  obtain ⟨_, _, start, _, before, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have fresh := start.2.2.2.2.2.1
  rw [before] at fresh
  obtain ⟨_, frames⟩ := L.site.2.2.2.1
  exact ⟨⟨st, L.site.1, by rw [frames]; rfl, L.begins.begins.step⟩,
    k, L.begins.listed, fresh, L.begins.taken, rfl⟩

theorem visited_value (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k) {key : SitePlace} {fuel : Nat}
    (none_ : key.offsets.isEmpty = true)
    (visit : (visitUntil c env y key fuel (ms (j + 1))
      (seenAt y key.fn key.offsets (ms (j + 1)) [])).isSome = true) :
    SiteValue c env (ms j) g k.index key (fun _ => 0) := by
  have empty := List.isEmpty_iff.mp none_
  obtain ⟨⟨last, final⟩, steps⟩ := Option.isSome_iff_exists.mp visit
  apply visitUntil_value (launch_starts run L) steps
  · intro i o at_ _
    rw [empty] at at_
    simp at at_
  · intro i o at_ _
    rw [empty] at at_
    simp at at_

/-- From the finite checks on one recorded call to the write at its
launch, with every selectable covering occurrence classified. -/
theorem applies_sound {rootTy : Machine SourcePt → Root → Option String}
    {declared : Machine SourcePt → Root → String → Prop} {outside : String → Prop}
    {ext : Machine SourcePt → Root → Prop} {corresponds : Machine SourcePt → SitePlace → Place → Prop}
    {typeOf : SitePlace → Option String} {ty : String} {w : MemberAt} {ctx : MemberCtx} {pos : SPos}
    {q : ResolvedPlace} {owner : ActId} {name source param : String} {fuel number arg operand : Nat}
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (after : j < t) (lt : t < p)
    (target : callTargetAt ctx pos number arg operand = some (param, some q))
    (ok : applies c env ms j t n g y k x a w ctx pos q owner name source param fuel = true)
    (names : CellsAtLaunch c env (siteReading c env)) (clear : ¬ Race (ms j).trace)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes siteCells typeOf outside rootTy ext corresponds)
    (typed : typeOf (ctx.name pos q) = some ty)
    (read : ∀ i, j ≤ i → i ≤ t → rootTy (ms i) a.place.root = some ty) :
    WriteAtLaunch c.code.launchView
      (physical c c.code.launchView (launchDenotes (siteReading c env))) siteCells typeOf
      (ms j) (ms t) g k a ty := by
  simp only [applies, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨⟨history, current⟩, covers⟩, kind⟩, ⟨⟨⟨place, plainName⟩, _⟩, stays⟩⟩,
    ⟨⟨⟨⟨view, positions⟩, root⟩, external⟩, cell⟩⟩, ⟨⟨noOffsets, selects⟩, visit⟩⟩ := ok
  have writers := checkWriters_sound history
  obtain ⟨made, write⟩ := indexedWrite_sound current
  obtain ⟨stmt, lookup, syntax_⟩ := callTargetAt_sound target
  obtain ⟨sel, base, stands, selected, reached, chosen⟩ := selectsPlace_sound (env := env) selects
  have value := visited_value run L noOffsets visit
  have plain : ¬ CopyRoot a.place.root := by
    rintro ⟨owner', i, eq⟩
    rw [place] at eq
    exact Segments.notCopy (a' := owner') plainName i eq
  have path : a.place.path = [] := by rw [place]; rfl
  have active : ∀ i, j ≤ i → i ≤ t → a.place.root.inLifetime (ms i) := by
    intro i _ hi
    rw [place]
    change owner ∈ (ms i).store.acts
    exact of_decide_eq_true (List.all_eq_true.mp stays i (List.mem_range.mpr (by omega)))
  have ordinary : ¬ OwnRelease (ms t) y a := by
    intro release
    have bad := release.1
    rw [kind] at bad
    cases bad
  have basis : ∀ i, j ≤ i → i ≤ t →
      PositionBasis rootTy typeOf corresponds (ms i) (ctx.name pos q) a.place := by
    intro i lo hi
    refine ⟨?_, ?_, ty, read i lo hi, .inl ⟨path, typed⟩⟩
    · intro l less
      rw [path] at less
      exact absurd less (Nat.not_lt_zero _)
    · simp [lastPart, path]
  refine L.write_at_launch (view := siteReading c env) run after lt made write ordinary
    (List.prefix_refl _) writers (memberEndPoint w) names clear live types
    (read t (Nat.le_of_lt after) (Nat.le_refl _)) active ?_
  intro d u m z v b last hit _
  have start := last.start
  obtain ⟨here, ran⟩ := Bool.and_eq_true_iff.mp (eachCover_sound covers start hit)
  have eq : b.place = a.place := of_decide_eq_true here
  have lo := hit.after
  have hi := hit.within
  refine .inr ⟨ctx, pos, [], [], stmt, .passed param, some q, view, positions, lookup, syntax_,
    .inl (performedBy_sound ran), ?_, ?_⟩
  · intro r x' some_ named
    cases some_
    rw [root] at named
    cases named
    exact external
  · intro key at_
    have keyEq : key = ctx.name pos q := by
      simpa [regionAccess, MemberCtx.access, cell] using at_.symm
    subst keyEq
    have original : (siteReading c env).place g.point g.act base = a.place := chosen
    refine ⟨_, fun _ => 0, sel, base, [], rfl, value, stands, selected, reached, ?_⟩
    simp only [original]
    refine ⟨.inl ⟨?_, by rw [eq]; exact plain⟩, ?_⟩
    · rw [eq, place]
      rfl
    · rw [eq]
      split
      · exact basis j (Nat.le_refl _) (Nat.le_of_lt after)
      · exact basis (d + 1) (by omega) (by omega)

#print axioms callTargetAt_sound
#print axioms selectsPlace_sound
#print axioms eachCover_sound
#print axioms applies_sound

end

/-- Both schedules, with the premises of `applies_sound` evaluated at
each write to `dst` and changed one at a time. -/
private def joint (program : Program) (count : Nat) : Option Bool := do
  let c : Started SiteCode := ⟨program.code, {}, EntryStart.formed_empty⟩
  let env := taking.unordered
  let steps ← traceOf c (fun _ k => k - 1) fuel (Machine.start c)
  let ms := machines (Machine.start c) steps
  let last ← steps.getLast?
  let (key, point) ← last.post.launches.find? fun (_, pt) => pt.pos == [4]
  let group := last.post.members.filter fun (_, k) => (k.origin, k.site) == key
  let (y, k) ← group.find? fun (_, k) => k.index == 0
  let (sibling, other) ← group.find? fun (_, k) => k.index == 1
  let (_, j) ← steps.zipIdx.find? fun (e, _) =>
    e.post.members.contains (y, k) && !e.pre.members.contains (y, k)
  let g ← rowFrame? (ms j) (.strand k.origin)
  guard (g.point == point && k.taken)
  -- A member that is a call keeps its caller, not a region. The region is
  -- the assignment's, and no defining installation is claimed here.
  let w ← ((rowFrame? (ms (j + 1)) (.strand sibling)).bind (·.point.inside))
  let site ← c.code.siteAt point
  let main ← c.code.base.source.fn? site.fn
  let member ← site.solo[k.index]?
  let ctx := site.ctx c.code.base.params c.code.base.source main member
  let (param, some q) ← callTargetAt ctx [4] 0 0 0 | none
  -- No other declaration, argument or operand of this call writes.
  guard ((callTargetAt ctx [4] 1 0 0).isNone && (callTargetAt ctx [4] 0 1 0).isNone &&
    (callTargetAt ctx [4] 0 0 1).isNone)
  let dst := binderName "dst" [1]
  let place := Place.binding ([], 0) dst
  let hits := (List.range steps.length).flatMap fun t =>
    (stepAccesses (ms t) (ms (t + 1))).zipIdx.filterMap fun ((z, a), n) => do
      guard (j < t && a.kind == .write && z == y && a.place == place)
      let x ← ((ms t).strand? z).bind (·.actor)
      return (t, n, x, a)
  guard (hits.length == count)
  return hits.all fun (t, n, x, a) =>
    let holds := fun y k name source =>
      applies c env ms j t n g y k x a w ctx [4] q ([], 0) name source param 8
    let by_ := fun pos how => performedBy c ms g ctx.f.name pos t n y a how
    t < steps.length && holds y k dst dst && !holds sibling k dst dst && !holds y other dst dst &&
      !holds y k (binderName "y" [2]) dst && !holds y k dst (binderName "y" [2]) &&
      -- The call at this position made it, and no other statement or parameter.
      by_ [4] (.passed "s") && !by_ [4] (.passed "v") && !by_ [4] .own && !by_ [5] .own &&
      !by_ [5] .inside && !by_ [3] .inside && inCallee c ms t n y

#guard joint afterLoop 1 == some true
#guard joint twice 2 == some true

/-- The syntax and the evidence of one source, from the finite checks. -/
theorem call_source {c : Started SiteCode} {ms : Nat → Machine SourcePt} {g : Frame SourcePt}
    {ctx : MemberCtx} {pos : SPos} {number arg operand u m : Nat} {param : String}
    {q : Option ResolvedPlace} {z : StrandId} {b : Access}
    (target : callTargetAt ctx pos number arg operand = some (param, q))
    (ran : wroteBy c ms g ctx pos u m z b (.passed param) q = true) :
    ∃ stmt, ctx.stmt? pos = some stmt ∧ WriteSyntax ctx pos stmt (.passed param) q ∧
      WroteAt c ms g ctx pos u m z b (.passed param) q := by
  obtain ⟨stmt, lookup, syntax_⟩ := callTargetAt_sound target
  exact ⟨stmt, lookup, syntax_, wroteBy_sound ran⟩

#print axioms call_source

/-- The second member of the run is a loop which accumulates `s` only by a
call and `k` by an assignment. -/
def reducing : Program :=
  { name := "a nested loop which accumulates through a call"
    source := programOf (["fn add(p: &u64, v: u64) -> result: unit writes(p) {", "  set p^ = p^ +wrap v;",
        "  return unit;", "}", "fn main() -> result: u64 pure {", "  let s = 10_u64;", "  let k = 20_u64;",
        "  let x = 0_u64;", "  set x = 5_u64;"] ++
      times 2 ["    add(p: &s, v: i);", "    set k = k +wrap i;"] ++ ["  return s;", "}"])
    watch := [] }

-- The join writes `s` after every call has returned. The call in the loop
-- is its source as the statement that accumulates the cell, with no call
-- open. The statement outside the loop, the other cell and an operand the
-- reduction does not name are refused. The run accumulates `k` as well, so
-- the loop's join writes that cell to the copy the member holds.
#eval show IO Unit from do
  let L ← IO.ofExcept (launched reducing [3] 1)
  let (s, k) := (binderName "s" [0], binderName "k" [1])
  let some (param, some q) := callTargetAt L.ctx [4, 0, 0] 0 0 0 | throw <| IO.userError "no accumulating call"
  expect "the operand" (param, q.place.root == .binding s) ("p", true)
  let name := L.ctx.f.name
  let sources := fun (e : Nat × Nat × StrandId × Access) =>
    let (u, m, z, b) := e
    [wroteBy L.c L.ms L.g L.ctx [4, 0, 0] u m z b (.passed param) (some q),
      performedBy L.c L.ms L.g name [4, 0, 0] u m z b (.passed param),
      wroteBy L.c L.ms L.g L.ctx [3] u m z b (.passed param) (some q),
      wroteBy L.c L.ms L.g L.ctx [4, 0, 0] u m z b (.passed param) none,
      wroteBy L.c L.ms L.g L.ctx [4, 0, 0] u m z b .consumed (some q),
      reducedAt L.c L.ms L.g name [4, 0, 1] u z b k, noOpenCall L.ms u z]
  expect "the join's write of the call's cell" ((L.writes s).map sources)
    [[true, false, false, false, false, false, true]]
  expect "the join's write of the other cell"
    ((L.writes k).length, (L.writesTo (copyPlace (L.y, 0) 1).root).map sources)
    (0, [[false, false, false, false, false, true, true]])

end MemberProbe.CopyCases
