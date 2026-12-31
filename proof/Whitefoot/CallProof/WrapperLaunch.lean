module

public import Whitefoot.CallProof.WrapperInput
public import Whitefoot.CallProof.HandBackHomes
public import Whitefoot.CallProof.MemberLayer

/-! # Recovering the actual launch before choosing the operand reading

A private argument may belong to a call, a statement, or an iteration.
The absence of function parameters alone does not decide which.
-/

@[expose] public section


namespace Kernel.CallProof.WrapperInput

open EndOf ReadyArrivalsProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {z y : StrandId} {st : Strand SourcePt} {g : Frame SourcePt}
  {A : ActId} {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
  {k : MemberKey}

/-- Both schedules install the whole batch. An ordered member has
its own logical origin but waits on the starter's physical stack. -/
def InstalledAt (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (p j : Nat) (st : Strand SourcePt) (g : Frame SourcePt)
    (entries : Launch.Entries SourcePt) (cells : List Cell) (next : SourcePt)
    (y : StrandId) (i : Nat) : Prop :=
  let count := (ms j).counts g.origin
  AtSite c (ms j) st g entries cells next ∧
  y = g.origin ++ [count.started + i] ∧
  ((∃ k : MemberKey, MemberLaunch c env ms p j st g entries cells next y k ∧ k.index = i) ∨
    (env.overlap g.origin count.sites = false ∧
      (y, ⟨g.origin, count.sites, i, false⟩) ∈ (ms (j+1)).members ∧
      ∃ store fs, Launch.Installed (ms j) (ms (j+1)) g.origin false entries [] store ∧
        st.frames = g :: fs ∧
        (ms (j+1)).strand? st.id = some { Launch.tick st with
          frames := Launch.column (Launch.childFrame g.origin) count.started entries ++
            { g with point := next } :: fs }))

/-- Align the recorded installation with the beginning asked about.
The two strand lookups also fix the physical strand, even at a nested site. -/
theorem launchOfWrapper (run : RunTo c env ms p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) A) (jp : j < p)
    (wrapper : ¬ FunctionAt c env ms p A) :
    ∃ entries cells next y i entry name home,
      InstalledAt c env ms p j st g entries cells next y i ∧
      entries[i]? = some entry ∧ A = (y, 0) ∧
      (∀ key, (ms (j+1)).store.root? (.binding A (entryName key)) = none) ∧
      (bindArgs {} A entry.2).root? (.binding A ("%arg." ++ name)) =
        some (.ref (Place.binding home name)) ∧
      (ms (j+1)).store.root? (.binding A ("%arg." ++ name)) =
        some (.ref (Place.binding home name)) := by
  unfold FunctionAt at wrapper
  obtain ⟨i, s, other, f, es, cs, pc, ip, start, site, idx, entry, name, home,
    atIndex, actor, bound, installed, empty⟩ := Classical.byContradiction wrapper
  obtain ⟨time, strand, frame⟩ := begins_once run begins jp start ip
  subst i s f
  have equal := Option.some.inj (start.running.2.2.1.symm.trans begins.running.2.2.1)
  subst other
  have idEq := StepWalk.found_id begins.running.2.2.1
  subst z
  subst A
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  have step := begins.step
  obtain ⟨look, pend, mode, ⟨fs, frames⟩, store, evs, row⟩ := id site
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨u, here, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (look.symm.trans here)
  have ready : Launch.Running c env (ms j) st g fs store evs (.overlap es cs pc) :=
    ⟨live, look, active, room, pend, mode, frames, row⟩
  have ok := Launch.reachedValid begins.running.1
  refine ⟨es, cs, pc, _, idx, _, name, home, ⟨site, rfl, ?_⟩, atIndex, rfl, empty, bound, installed⟩
  cases choice : env.overlap g.origin ((ms j).counts g.origin).sites
  · obtain ⟨batch, stack⟩ := Launch.orderedLaunch ok ready choice step
    exact .inr ⟨choice, (batch.entry idx _ atIndex).1, store, fs, batch, frames, stack⟩
  have left := Launch.takenExact ready choice step
  have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some look)).1 atIndex
  have parent := left.parentAt (List.mem_of_find?_eq_some look) rfl
  have batch := (Launch.takenLaunch ok ready choice step parent rfl).1
  have member := (batch.entry idx _ atIndex).1
  let key : MemberKey := ⟨g.origin, ((ms j).counts g.origin).sites, idx, true⟩
  exact .inl ⟨key, ⟨⟨jp, begins, member, rfl⟩, site, choice, rfl, rfl,
    ⟨_, child⟩, lt, rfl⟩, rfl⟩

/-- A proper descendant can only have been started after the
ancestor ran a row. Use the first edge out of the ancestor, even
if several intermediate activations have already returned. -/
private theorem ancestorRan {t : Nat} {x : ActId} (below : BegunFrom c env ms t A x) :
    x = A ∨ ∃ q < t, ∃ s u f, RunningFrame c env (ms q) s u f ∧ f.act = A := by
  induction below with
  | self => exact .inl rfl
  | step _ begins early ih =>
    rcases ih with same | ran
    · exact .inr ⟨_, early, _, _, _, begins.running, same⟩
    · exact .inr ran

/-- Direct actors need a running row. For a descendant, the actual
beginning of the next activation on its chain supplies one. -/
theorem readyBy {t : Nat} {x : ActId} (run : RunTo c env ms p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) A) (jp : j < p)
    (tp : t ≤ p) (below : BegunFrom c env ms p A x)
    (present : FrameStep.Allocated (ms t) x)
    (direct : x = A → ∃ q ≤ t, ∃ s u f, RunningFrame c env (ms q) s u f ∧ f.act = A) :
    ∃ e ≤ t, FirstRuns c env ms j A e := by
  have occurrence : ∃ q ≤ t, ∃ s u f, RunningFrame c env (ms q) s u f ∧ f.act = A := by
    rcases ancestorRan (begun_at run tp below present) with same | ⟨q, qt, ran⟩
    · exact direct same
    · exact ⟨q, Nat.le_of_lt qt, ran⟩
  obtain ⟨q, qt, _, _, f, ran, eq⟩ := occurrence
  have jq := begun_later run begins jp (show BegunFrom c env ms p A f.act from
    by rw [eq]; exact .self) (Nat.le_trans qt tp) (running_allocated ran)
  obtain ⟨e, le, first⟩ := first_exists (ms := ms) jq ran eq
  exact ⟨e, Nat.le_trans le qt, first⟩

/-- Transport only the saved formal slots. An earlier sibling can
change the caller's other bindings while the member waits. -/
theorem firstWithoutFormals {T K : Type} {prog : Prog T K} {r : Realization T SourcePt}
    {e : Nat} (refs : ReferencesKept c env prog r ms p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) A)
    (empty : ∀ key, (ms (j+1)).store.root? (.binding A (entryName key)) = none)
    (first : FirstRuns c env ms j A e) (le : e ≤ p) :
    (∀ key, (ms e).store.root? (.binding A (entryName key)) = none) ∧
    (∀ root, ¬ RefersTo (ms e).store A root) ∧
    ∀ u, FirstRuns c env ms j A u → u = e := by
  have absent := fun key =>
    (refs.entries (j+1) e A key first.after le begins.begun first.has).trans (empty key)
  refine ⟨absent, ?_, ?_⟩
  · rintro root ⟨key, sel, get, _⟩
    simp [rootSel, absent] at get
  intro u other
  obtain ⟨s, strand, f, active, act⟩ := first.runs
  obtain ⟨s', strand', f', active', act'⟩ := other.runs
  exact Nat.le_antisymm
    (Nat.le_of_not_lt fun lt => other.first e s strand f first.after lt active act)
    (Nat.le_of_not_lt fun lt => first.first u s' strand' f' other.after lt active' act')

#print axioms readyBy
#print axioms firstWithoutFormals

/-- Binding another argument can replace a value but never removes a
slot. This holds even when the input list contains repeated names. -/
private theorem absentInput {args : Launch.Args} {key : String}
    (empty : (bindArgs {} A args).root? (.binding A key) = none) :
    ∀ arg ∈ args, arg.1 ≠ key := by
  let put := fun (u : Store) (arg : String × Held) => u.setRoot (.binding A arg.1) (some arg.2)
  have aux : ∀ xs : Launch.Args, ∀ u : Store,
      (xs.foldl put u).root? (.binding A key) = none →
      u.root? (.binding A key) = none ∧ ∀ arg ∈ xs, arg.1 ≠ key := by
    intro xs
    induction xs with
    | nil => exact fun _ h => ⟨h, fun _ mem => by cases mem⟩
    | cons arg xs ih =>
      intro u h
      obtain ⟨here, rest⟩ := ih (put u arg) h
      unfold put at here
      by_cases same : key = arg.1
      · rw [same, Store.root?_setRoot_same] at here
        cases here
      rw [Store.root?_setRoot_ne _ _ _ _ (fun eq => same (Root.binding.inj eq).2)] at here
      refine ⟨here, ?_⟩
      intro b mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact Ne.symm same
      · exact rest b later
  exact (aux args (({} : Store).beginActivation A) empty).2

/-- Recover both name conditions of WrapperOperands from the same
installation as the non-function witness. Only the call role forces
a statement site. An iteration keeps its own argument list. -/
theorem launchNames (L : MemberLaunch c env ms p j st g entries cells next y k)
    (empty : ∀ key, (ms (j+1)).store.root? (.binding (y, 0) (entryName key)) = none) :
    ((entries[k.index]'L.index).1.callAct? = some g.act →
      (∃ site, c.code.siteAt g.point = some site ∧ site.form = .run) ∧
      ∀ arg ∈ g.point.refs, ∀ key, arg.1 ≠ entryName key) ∧
    (∀ arg ∈ (entries[k.index]'L.index).2, ∀ key, arg.1 ≠ entryName key) := by
  have fresh : ∀ arg ∈ (entries[k.index]'L.index).2, ∀ key, arg.1 ≠ entryName key := by
    intro arg mem key
    have apart : ∀ v ∈ Launch.copies cells, v.1 ≠ entryName key := by
      intro v h eq
      have reserved := Launch.copyNames cells v h
      rw [eq, SourceNames.entry key] at reserved
      contradiction
    exact absentInput ((L.argument _ apart).symm.trans (empty key)) arg mem
  refine ⟨?_, fresh⟩
  intro called
  obtain ⟨site, found, role⟩ := HandBackHomes.entryRole L.site (List.getElem?_eq_getElem L.index)
  have form : site.form = .run := by
    rcases role with special | ⟨w, inside⟩
    · exact special.1
    have uncalled : ∀ pt : SourcePt, pt.inside = some w → pt.callAct? = none := by
      intro pt h
      cases role : pt.caller with
      | none => simp [SourcePt.callAct?, role]
      | some who =>
        cases who <;> simp [SourcePt.callAct?, SourcePt.inside, role] at h ⊢
    rw [uncalled _ inside] at called
    cases called
  obtain ⟨_, _, _, _, _, _, _, _, args⟩ := arguments L.site found form L.index called
  refine ⟨⟨site, found, form⟩, ?_⟩
  intro arg mem
  exact fresh arg (by rw [args]; exact List.mem_append_right _ mem)

#print axioms launchNames

/-- Ordinary members can supply a layer without a call wrapper.
A home different from the starter requires a separate selection at
that home and cannot be identified with the starter by this lemma. -/
theorem ordinaryLayer {T : Type} [DecidableEq T] {r : Realization T SourcePt}
    {t n : Nat} {s : StrandId} {x : ActId} {a : Access} {w : MemberAt}
    {name fn : String} {i : Nat} {raw : List RStep} {steps : List (StepR T)} {l : Loc T}
    (L : MemberLaunch c env ms p j st g entries cells next y k)
    (run : RunTo c env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (below : BegunFrom c env ms p (y, 0) x)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (empty : ∀ key, (ms (j+1)).store.root? (.binding (y, 0) (entryName key)) = none)
    (inside : (entries[k.index]'L.index).1.inside = some w)
    (outer : (name, g.act) ∈ w.outer)
    (fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name)
    (site : r.site g.point = some (fn, i))
    (resolved : (r.states fn i).resolve ⟨.binding name, raw⟩ = some (.path ⟨.binding name, steps⟩))
    (path : l = .path ⟨.binding name, steps⟩ ∨ a.writes = false ∧
      l ∈ (Loc.path ⟨.binding name, steps⟩).positionReads (r.states fn i).tc)
    (hit : Hit (r.states fn i).tc (r.val (ms j) g) (ms j).store g.act (r.targets (ms j) g)
      a.writes a.place l.duringCall) :
    WrapperLayer c r env ms j st g (y, 0) t n s x a := by
  obtain ⟨_, look, act⟩ := made.actor
  have jt := begun_later run L.begins.begins L.begins.lt below (Nat.le_of_lt lt)
    (actor_allocated (run.started (Nat.le_of_lt lt)) (List.mem_of_find?_eq_some look) act)
  have saved := HandBackHomes.ordinaryInput L.site L.installed
    (List.getElem?_eq_getElem L.index) inside outer fresh
  rw [← L.id] at saved
  exact ⟨ordinary, L.first run (Nat.lt_of_le_of_lt jt lt), empty, entries, cells, next,
    L.site, L.choice, k.index, _, name, List.getElem?_eq_getElem L.index,
    congrArg (fun v => (v, 0)) L.id, saved.2.2.1, saved.2.2.2, fn, i, raw, site, steps,
    l, resolved, path, hit⟩

#print axioms launchOfWrapper
#print axioms ordinaryLayer

end Kernel.CallProof.WrapperInput
