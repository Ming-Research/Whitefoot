module

public import Whitefoot.SafetyProof.WaitingTurns

/-!
# An atomic statement's effect, a join and the host's steps, in the source's names

A strand whose atomic statement has begun evaluates the statement's test on the
store, and takes effect where it is true. The projected run evaluates the same
test on the store in the other names, and it gives the same truth
(`Before.guardTurn`). A strand that joins contexts takes the results of contexts
that have completed: no frame of theirs is left, so the names move nothing they
owned, and a result is a value, which names nothing (`Before.joinTurn`). The
host's own steps are the same in both runs (`Stood.produceTurn`,
`Stood.terminateTurn`).
-/

@[expose] public section


namespace Kernel.MemberEntry

open NamedSteps DescribeProof.MemberStacks

variable {Ty : Type} {nodes : NodeMap SourcePt Ty} {tests : StrandId → List Held → Test}
  {steps : StrandId → Nat → Nat} {g : Root → Root}

/-! ## A guard's test under other names -/

/-- A test gives the same truth on the store in the other names. -/
theorem evalTest_named {P Q : Type} {f : Strand P → Strand Q} {m : Machine P} {n : Machine Q}
    (h : Reading g f m n) (R : Names g) {hs : List ObjId} {t t' : Test} (along : RowsAlong.TestAlong g t t') :
    ∀ {acc acc' : List Access} {b : Bool} {reads : List Access}, evalTest hs t m.store acc = .ok (b, reads) →
      ∃ reads', evalTest hs t' n.store acc' = .ok (b, reads') := by
  induction along with
  | read p _ ih =>
    intro acc acc' b reads ok
    simp only [evalTest] at ok
    split at ok
    · cases ok
    · rename_i v admits held noWord
      obtain ⟨reads', more⟩ := ih v (acc' := acc' ++ [{ kind := .read, place := p.renamed g }]) ok
      have admits' : ({ kind := .read, place := p.renamed g } : Access).defined n.store hs = true :=
        (h.defined R { kind := .read, place := p } hs).trans admits
      have held' := h.get R held
      refine ⟨reads', ?_⟩
      cases root : (p.renamed g).root with
      | word w => exact absurd (R.inj _ _ (Eq.trans root (R.map.word w).symm)) (noWord w)
      | _ =>
        simp only [evalTest, root, admits', held']
        exact more
    · cases ok
  | result b =>
    intro acc acc' b' reads ok
    simp only [evalTest] at ok
    cases ok
    exact ⟨_, rfl⟩
  | outside why =>
    intro acc acc' b reads ok
    simp only [evalTest] at ok
    cases ok

private theorem header_cases (info : PosLookup) (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) :
    atomicHeaderBy info prm src pt act = {} ∨
      ∃ pi readOnly, atomicHeaderBy info prm src pt act = atomicHeader prm src pt act pi readOnly := by
  unfold atomicHeaderBy
  cases src.fn? pt.fn with
  | none => exact .inl rfl
  | some f =>
    dsimp only
    cases info f pt.pos with
    | none => exact .inl rfl
    | some pi =>
      dsimp only
      cases atomicChoice prm src pt (atomicTargets pi.stmt).length with
      | error _ => exact .inl rfl
      | ok c => exact .inr ⟨pi, c.2, rfl⟩

/-- The test of an atomic statement of an activation whose names stay. -/
theorem header_along {act : ActId} (fixed : Fixed g act) (info : PosLookup) (prm : RowParams) (src : Source)
    (pt : SourcePt) (seen : List Held) :
    RowsAlong.TestAlong g ((atomicHeaderBy info prm src pt act).test seen)
      ((atomicHeaderBy info prm src pt act).test (seen.map (Held.renamed g))) := by
  rcases header_cases info prm src pt act with eq | ⟨pi, readOnly, eq⟩
  · rw [eq]
    exact .result true
  · rw [eq]
    exact (RowsAlong.header_along fixed prm src pt pi readOnly []).test seen

/-! ## What a join takes -/

section Joins

variable {b : Started SiteCode} {env : Env} {m m' : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}

/-- The result of a context is a value: it names nothing. -/
theorem results_plain (reach : Reaches b env (Machine.start b) m) :
    ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none := by
  refine reaches_invariant (fun m : Machine SourcePt => ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none)
    ?_ ?_ reach
  · intro x mem v res
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
    subst mem
    cases res
  · intro a c src before ih step x mem v res
    have S := FrameReach.struct_reaches before
    rcases FrameReach.taken S.inv S.nd S.org step with ⟨same, _⟩ | ⟨y, X, new, gone, B, look, moved, _⟩
    · rw [same] at mem
      exact ih x mem v res
    · rcases moved.strands x mem with is | ⟨old, _⟩ | born
      · rw [is] at res
        rcases moved.result v res with was | ⟨none_, _⟩
        · exact ih y (List.mem_of_find?_eq_some look) v was
        · exact none_
      · exact ih x old v res
      · rw [(FrameReach.Struct.moved_born moved x born).result] at res
        cases res

theorem value_renamed {v : Held} (plain : v.targets = none) : v.renamed g = v := by
  cases v with
  | owned _ => rfl
  | ref _ _ => cases plain
  | range _ _ _ => cases plain

/-- The contexts a strand takes at a join have completed, so no member's names
move an activation of theirs. -/
theorem fixed_joined {c : SiteCode} (here : Located c m) (taken : stepBy b env m s = some m')
    (found : m.strand? s = some st) (owes : st.pending = []) {ids : List StrandId} {next : SourcePt}
    (mode : st.mode = .joining ids [] next) : ∀ i ∈ ids, Fixed (viewNames m.running) (i, 0) := by
  obtain ⟨m₁, es, ran⟩ := stepBy_next taken
  obtain ⟨live, ⟨st', hit, active⟩, going⟩ := stepStrand_next_shape ran
  obtain rfl : st = st' := Option.some.inj (found.symm.trans hit)
  rw [stepStrand_join live found active going owes mode] at ran
  split at ran
  · cases ran
  rename_i waits
  intro i at_
  obtain ⟨y, hy, id_⟩ := here.inv.kids st (List.mem_of_find?_eq_some found) i
    (.inl (by rw [mode]; exact List.contains_iff_mem.mpr at_))
  have complete : y.completed = true := by
    have look : m.strand? i = some y := id_ ▸ strand?_of_nodup here.inv.nd hy
    unfold waitingAtJoin at waits
    have all := List.find?_eq_none.mp waits i at_
    rw [look] at all
    cases done : y.completed with
    | true => rfl
    | false => simp [done] at all
  refine here.unframed ?_
  rintro base ⟨t, ht, f, hf, same, _⟩
  have top : (i, 0) ∈ FrameReach.owned t := same ▸ owned_frame hf
  have one : t = y := SerialSites.nodup_inj here.inv.nd t ht y hy ((here.inv.apart t ht y hy _ top).2 id_.symm)
  subst one
  rw [here.inv.done t ht complete] at top
  cases top

end Joins

/-- The stack after a turn that only moves the frame's point. -/
theorem stack_moves {counts : StrandId → Counts} {a : Frame SourcePt} {as : List (Frame SourcePt)}
    {y : Frame (InOrder.Point SourcePt)} {ys : List (Frame (InOrder.Point SourcePt))}
    {L : SourcePt → SourcePt → Prop} {E : SourcePt → Prop}
    (after : Stacks g L E (fun q => .own (q.atSite g)) (namedStack nodes g) counts a as y ys)
    {next next' : SourcePt} (on : L next next') :
    namedStack nodes g ({ a with point := next } :: as) = { y with point := .own (next.atSite g) } :: ys :=
  (after.here _ _ on).trans
    (congrArg (fun q => ({ y with point := q } : Frame (InOrder.Point SourcePt)) :: ys) (after.point _ _ on).symm)

namespace Before

variable {b : Started SiteCode} {ty : SourceTyping} {env env' : Env} {ms : Nat → Machine SourcePt} {i : Nat}
  {n : Machine (InOrder.Point SourcePt)} {s : StrandId} {st : Strand SourcePt} {a : Frame SourcePt}
  {as : List (Frame SourcePt)}

/-- A turn at which an atomic statement takes effect. Its strand waits outside
every member. -/
theorem guardTurn (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (found : (ms i).strand? s = some st) (owes : st.pending = []) {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt} (mode : st.mode = .atomic o header seen next)
    (frames : st.frames = a :: as) : Turned b env' ms i nodes steps n s st := by
  have here := B.placed I
  have mem := List.mem_of_find?_eq_some found
  have plain := WaitingOutside.waiting_plain I B.reach mem mode frames
  have next_ := (WaitingPoints.waiting_near I B.reach mem frames (congrArg Mode.onward mode)).plain plain
  have fixed : Fixed (viewNames (ms i).running) a.act := here.fixed mem frames (by simp [SourcePt.inside, plain])
  obtain ⟨f, rest, stack, same⟩ := waitingHeader_of_rows (c := b) b.code.givesHeaders B.reach mem mode
  obtain ⟨is, _⟩ := List.cons.inj (frames.symm.trans stack)
  rw [← is, b.code.headerAt_source (by intro w is; rw [plain] at is; cases is)] at same
  have words : header.words = [] := (congrArg Atomic.words same).trans (atomicHeaderBy_words _ _ _ _ _)
  have test : header.test = (atomicHeaderBy posInfo b.code.base.params b.code.base.source a.point a.act).test := by
    have tests_ := congrArg Atomic.test same
    exact tests_
  have names : Names (viewNames (ms i).running) := ⟨viewNames_rootMap _, viewNames_injective _⟩
  obtain ⟨n', step, more⟩ := B.read.stepGuard (d := InOrder.Program.mk b) (namedStack_empty nodes _)
    readStrand_origin B.orders here.inv.nd B.taken B.ready found owes mode words frames (namedStack_plain plain as)
    (stack_moves (counts := (ms i).counts) plainStacks (samePlain next_)) (by
      intro reads ok
      have values : (seen.map fun x => (x.1.renamed (viewNames (ms i).running), x.2)).map (·.1) =
          (seen.map (·.1)).map (Held.renamed (viewNames (ms i).running)) := by
        rw [List.map_map, List.map_map] <;> rfl
      rw [B.tested st mem o header seen next mode, values, test]
      rw [test] at ok
      exact evalTest_named B.read names (header_along fixed _ _ _ _ _) ok)
  refine ⟨n', tests, step, more, B.tested.kept B.reach B.taken found ?_⟩
  rintro ⟨_, runs⟩
  rw [mode] at runs
  cases runs

/-- A turn at which the strand takes the results of contexts it joins. The stack
is read as it is for the frame's own rows. -/
theorem joinTurn (B : Before b env env' ms i nodes tests steps n s) (I : CalleeRows.Inputs b ty)
    (found : (ms i).strand? s = some st) (owes : st.pending = []) {ids : List StrandId} {next next' : SourcePt}
    (mode : st.mode = .joining ids [] next) (frames : st.frames = a :: as) {y : Frame (InOrder.Point SourcePt)}
    {ys : List (Frame (InOrder.Point SourcePt))}
    (stack : namedStack nodes (viewNames (ms i).running) (a :: as) = y :: ys)
    {L : SourcePt → SourcePt → Prop} {E : SourcePt → Prop}
    (after : Stacks (viewNames (ms i).running) L E (fun q => .own (q.atSite (viewNames (ms i).running)))
      (namedStack nodes (viewNames (ms i).running)) (ms i).counts a as y ys)
    (on : L next next') : Turned b env' ms i nodes steps n s st := by
  have here := B.placed I
  have straight : st.redirect = [] := by
    have flat := here.straight st (List.mem_of_find?_eq_some found)
    unfold Strand.reach at flat
    split at flat <;> exact flat
  obtain ⟨n', step, more⟩ := B.read.stepJoin (d := InOrder.Program.mk b)
    ⟨viewNames_rootMap _, viewNames_injective _⟩ (namedStack_empty nodes _) readStrand_origin B.orders here.inv.nd
    B.taken B.ready found owes straight mode (fixed_joined here B.taken found owes mode)
    (fun x mem v res => value_renamed (results_plain B.reach x mem v res)) frames stack (stack_moves after on)
  refine ⟨n', tests, step, more, B.tested.kept B.reach B.taken found ?_⟩
  rintro ⟨_, runs⟩
  rw [mode] at runs
  cases runs

end Before

/-! ## The host's own steps -/

namespace Stood

variable {b : Started SiteCode} {ty : SourceTyping} {env env' : Env} {ms : Nat → Machine SourcePt} {i : Nat}
  {n : Machine (InOrder.Point SourcePt)} {s : StrandId}

/-- The projected run takes the host's step, and is read so after it. -/
def Hosted (b : Started SiteCode) (env' : Env) (ms : Nat → Machine SourcePt) (i : Nat) (nodes : NodeMap SourcePt Ty)
    (tests : StrandId → List Held → Test) (steps : StrandId → Nat → Nat) (n : Machine (InOrder.Point SourcePt))
    (src : StepSource) : Prop :=
  ∃ n', stepAt (InOrder.Program.mk b) env' n src = some n' ∧
    Reading (viewNames (ms i).running) (readStrand nodes (viewNames (ms i).running) tests steps) (ms (i + 1)) n' ∧
    Tested (ms (i + 1)) tests

private theorem may (B : Stood b env env' ms i nodes tests steps n) (host : (ms i).hostMay env = true) :
    n.hostMay env' = true := by
  have live : (ms i).ended.isNone = true := (Bool.and_eq_true_iff.mp host).1
  show (n.ended.isNone && !n.exhausted env') = true
  rw [B.read.ended, live, B.ready] <;> rfl

private theorem produced_mode {m m' : Machine SourcePt} (step : stepAt b env m (.host s) = some m')
    {X : Strand SourcePt} (look : m'.strand? s = some X) :
    ∃ k dest writes next v, X.mode = .host k dest writes next (some v) := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i y here
  split at step <;> try contradiction
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  cases step
  rw [show ∀ (u : Machine SourcePt) (es : List Effect) (t : StrandId), (commit u es).strand? t = u.strand? t from
    fun _ _ _ => rfl] at look
  have id : y.id = s := StepWalk.found_id here
  have eq := ChildEvents.strand?_setStrand (by exact id) look
  rw [eq]
  exact ⟨_, _, _, _, _, rfl⟩

/-- The host gives the outcome of a strand's call. -/
theorem produceTurn (B : Stood b env env' ms i nodes tests steps n) (I : CalleeRows.Inputs b ty)
    (stay : RowsStayLocalIn b env (ms (i + 1))) (taken : stepAt b env (ms i) (.host s) = some (ms (i + 1))) :
    Hosted b env' ms i nodes tests steps n (.host s) := by
  have here := B.placed I
  have ran := taken
  simp only [stepAt] at ran
  split at ran
  · rename_i host
    cases found : (ms i).strand? s with
    | none =>
      simp only [produceStep, found] at ran
      cases ran
    | some st =>
      have id_ : st.id = s := StepWalk.found_id found
      have straight : st.redirect = [] := by
        have flat := here.straight st (List.mem_of_find?_eq_some found)
        unfold Strand.reach at flat
        split at flat <;> exact flat
      obtain ⟨n', step, more⟩ := B.read.stepProduce ⟨viewNames_rootMap _, viewNames_injective _⟩
        (namedStack_empty nodes _) readStrand_origin B.orders found straight (fun call dest writes next mode =>
          .ofValues B.same (stay.2.1 (ms i) (ms (i + 1)) st call dest writes next B.reach (by rw [id_]; exact taken)
            (.refl _) (by rw [id_]; exact found) mode)) ran
      refine ⟨n', ?_, more, ?_⟩
      · show (if n.hostMay env' = true then produceStep env' n s else none) = some n'
        rw [ite_eq_left (may B host)]
        exact step
      · intro x mem o h seen next mode
        have look := strand?_of_nodup (strandIds_nodup (B.reach.tail (s := .host s) taken)) mem
        by_cases own : x.id = s
        · rw [own] at look
          obtain ⟨_, _, _, _, _, is⟩ := produced_mode taken look
          rw [is] at mode
          cases mode
        · have was := StepHistory.modeOther (src := .host s) B.reach taken own look mode
          exact B.tested x (List.mem_of_find?_eq_some was) o h seen next mode
  · cases ran

/-- The host ends the execution. -/
theorem terminateTurn (B : Stood b env env' ms i nodes tests steps n)
    (taken : stepAt b env (ms i) .terminate = some (ms (i + 1))) :
    Hosted b env' ms i nodes tests steps n .terminate := by
  have ran := taken
  simp only [stepAt] at ran
  split at ran
  · rename_i host
    obtain ⟨n', step, more⟩ := B.read.stepTerminate B.orders ran
    refine ⟨n', ?_, more, ?_⟩
    · show (if n.hostMay env' = true then terminateStep env' n else none) = some n'
      rw [ite_eq_left (may B host)]
      exact step
    · intro x mem
      rw [HeldLive.terminateStrands taken] at mem
      exact B.tested x mem
  · cases ran

end Stood

#print axioms Before.guardTurn
#print axioms Before.joinTurn
#print axioms Stood.produceTurn
#print axioms Stood.terminateTurn

end Kernel.MemberEntry
