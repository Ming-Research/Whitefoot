module

public import Whitefoot.CallProof.WrapperInput
public import Whitefoot.CallProof.HandBackHomes
public import Whitefoot.CallProof.MemberLayer
public import Whitefoot.CalleeReady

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
    exact .inr ⟨rfl, (batch.entry idx _ atIndex).1, store, fs, batch, frames, stack⟩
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

/-- Either schedule installs the whole batch from this turn. -/
theorem InstalledAt.batch {i : Nat} (at_ : InstalledAt c env ms p j st g entries cells next y i) :
    ∃ taken extra store, Launch.Installed (ms j) (ms (j+1)) g.origin taken entries extra store := by
  obtain ⟨_, _, ⟨_, L, _⟩ | ⟨_, _, _, _, batch, _⟩⟩ := at_
  · exact ⟨_, _, _, L.installed⟩
  · exact ⟨_, _, _, batch⟩

/-- An access of the member or of one begun from it follows the member's
first row. It needs no choice of schedule and no equality of stores. -/
theorem readyAt {t n : Nat} {s : StrandId} {x : ActId} {a : Access} (run : RunTo c env ms p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) A) (jp : j < p) (lt : t < p)
    (made : MadeAt ms t n s x a) (below : BegunFrom c env ms p A x) :
    ∃ e ≤ t, FirstRuns c env ms j A e := by
  obtain ⟨_, look, act⟩ := made.actor
  refine readyBy run begins jp (Nat.le_of_lt lt) below
    (actor_allocated (run.started (Nat.le_of_lt lt)) (List.mem_of_find?_eq_some look) act) ?_
  intro same
  obtain ⟨q, le, s', u, f, active, eq⟩ := CalleeRows.ranBy run lt made
  exact ⟨q, le, s', u, f, active, eq.trans same⟩

#print axioms readyAt

section Layer
variable {T K : Type} [DecidableEq T] {prog : Prog T K} {r : Realization T SourcePt}
  {t n i k : Nat} {s : StrandId} {x d : ActId} {a : Access} {name fn : String}
  {entry : SourcePt × Launch.Args} {names : Root → Root} {raw : List RStep}
  {steps : List (StepR T)} {l : Loc T} {sel : Sel} {q : Place}

/-- The row evidence of one access from its installation. The first turn
comes from the run. The operand and its selection stay premises of the
same launch index, name and home. -/
theorem layerAt (at_ : InstalledAt c env ms p j st g entries cells next y i)
    (run : RunTo c env ms p) (refs : ReferencesKept c env prog r ms p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) (y, 0)) (jp : j < p) (lt : t < p)
    (made : MadeAt ms t n s x a) (below : BegunFrom c env ms p (y, 0) x)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (empty : ∀ key, (ms (j+1)).store.root? (.binding (y, 0) (entryName key)) = none)
    (index : entries[i]? = some entry)
    (bound : (bindArgs {} (y, 0) entry.2).root? (.binding (y, 0) ("%arg." ++ name)) =
      some (.ref (Place.binding d name)))
    (installed : (ms (j+1)).store.root? (.binding (y, 0) ("%arg." ++ name)) =
      some (.ref (Place.binding d name)))
    (back : HandBackPath c env ms j d g.act)
    (mapped : names (.binding g.act name) = .binding d name)
    (site : r.site g.point = some (fn, k))
    (resolved : (r.states fn k).resolve ⟨.binding name, raw⟩ = some (.path ⟨.binding name, steps⟩))
    (path : l = .path ⟨.binding name, steps⟩ ∨ a.writes = false ∧
      l ∈ (Loc.path ⟨.binding name, steps⟩).positionReads (r.states fn k).tc)
    (select : l.duringCall.select (r.states fn k).tc (r.val (ms j) g) ((ms j).store.renamed names)
      g.act (r.targets (ms j) g) = some sel)
    (mem : q ∈ (MemberSelections.renamed names sel).accessed a.writes)
    (covers : q.covers a.place = true) :
    InstalledLayer c r env ms j st g (y, 0) t n s x a := by
  obtain ⟨e, le, first⟩ := readyAt run begins jp lt made below
  have none_ := (firstWithoutFormals refs begins empty first (Nat.le_trans le (Nat.le_of_lt lt))).1
  exact ⟨ordinary, ⟨e, le, first, none_⟩, empty, entries, cells, next, at_.1, i, entry, name, d,
    index, congrArg (fun v => (v, 0)) at_.2.1, bound, installed, .inl ⟨back, names, mapped, fn, k, raw,
    site, steps, l, resolved, path, sel, select, q, mem, covers⟩⟩

#print axioms layerAt

/-- The row evidence of an access under a place that the member borrowed as it
began. The installed input that tells it from a function comes from the same
launch and index, and so do the first turn and the absence of saved formals. -/
theorem lentAt {A : ActId} {key : String} (run : RunTo c env ms p) (refs : ReferencesKept c env prog r ms p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) A) (jp : j < p) (lt : t < p)
    (made : MadeAt ms t n s x a) (below : BegunFrom c env ms p A x)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a) (wrapper : ¬ FunctionAt c env ms p A)
    (lent : LentBy ms j (t + 1) A key a.place) : InstalledLayer c r env ms j st g A t n s x a := by
  obtain ⟨entries, cells, next, y, i, entry, name, home, at_, index, rfl, empty, bound, installed⟩ :=
    launchOfWrapper run begins jp wrapper
  obtain ⟨e, le, first⟩ := readyAt run begins jp lt made below
  have none_ := (firstWithoutFormals refs begins empty first (Nat.le_trans le (Nat.le_of_lt lt))).1
  exact ⟨ordinary, ⟨e, le, first, none_⟩, empty, entries, cells, next, at_.1, i, entry, name, home,
    index, congrArg (fun v => (v, 0)) at_.2.1, bound, installed, .inr ⟨key, lent⟩⟩

#print axioms lentAt

/-- An ordinary member takes each name from its own home, which may be
an ancestor of the starter. The same renaming gives the selection. -/
theorem ordinaryLayer {ty : SourceTyping} {w : MemberAt} (inputs : CalleeRows.Inputs c ty)
    (at_ : InstalledAt c env ms p j st g entries cells next y i)
    (run : RunTo c env ms p) (refs : ReferencesKept c env prog r ms p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) (y, 0)) (jp : j < p) (lt : t < p)
    (made : MadeAt ms t n s x a) (below : BegunFrom c env ms p (y, 0) x)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (empty : ∀ key, (ms (j+1)).store.root? (.binding (y, 0) (entryName key)) = none)
    (index : entries[i]? = some entry) (inside : entry.1.inside = some w)
    (outer : (name, d) ∈ w.outer) (fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name)
    (site : r.site g.point = some (fn, k))
    (resolved : (r.states fn k).resolve ⟨.binding name, raw⟩ = some (.path ⟨.binding name, steps⟩))
    (path : l = .path ⟨.binding name, steps⟩ ∨ a.writes = false ∧
      l ∈ (Loc.path ⟨.binding name, steps⟩).positionReads (r.states fn k).tc)
    (select : l.duringCall.select (r.states fn k).tc (r.val (ms j) g)
      ((ms j).store.renamed (swapOwner g.act (homeIn g.point.inside g.act)))
      g.act (r.targets (ms j) g) = some sel)
    (mem : q ∈ (MemberSelections.renamed (swapOwner g.act (homeIn g.point.inside g.act)) sel).accessed a.writes)
    (covers : q.covers a.place = true) :
    InstalledLayer c r env ms j st g (y, 0) t n s x a := by
  obtain ⟨_, _, _, batch⟩ := at_.batch
  have saved := HandBackHomes.ordinaryInput at_.1 batch index inside outer fresh
  have actor : y = g.origin ++ [((ms j).counts g.origin).started + i] := at_.2.1
  dsimp only at saved
  rw [← actor] at saved
  obtain ⟨home, _, bound, installed⟩ := saved
  have back := HandBackHomes.startHome inputs (run.before (Nat.le_of_lt jp)) begins.running name
  rw [← home] at back
  refine layerAt at_ run refs begins jp lt made below ordinary empty index bound installed back
    ?_ site resolved path select mem covers
  simp [swapOwner, ← home]

#print axioms ordinaryLayer

/-- The wrapper of a call statement reads its operands in the starter. A
whole binding needs no further selection, so the write a sibling makes
to other storage while this member waits does not matter. -/
theorem callLayer {src : SourceSite}
    (at_ : InstalledAt c env ms p j st g entries cells next y i)
    (run : RunTo c env ms p) (refs : ReferencesKept c env prog r ms p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) (y, 0)) (jp : j < p) (lt : t < p)
    (made : MadeAt ms t n s x a) (below : BegunFrom c env ms p (y, 0) x)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (empty : ∀ key, (ms (j+1)).store.root? (.binding (y, 0) (entryName key)) = none)
    (index : entries[i]? = some entry) (called : entry.1.callAct? = some g.act)
    (found : c.code.siteAt g.point = some src) (form : src.form = .run)
    (input : ("%arg." ++ name, Held.ref (Place.binding g.act name)) ∈ entry.2)
    (fresh : ∀ arg ∈ g.point.refs, arg.1 ≠ "%arg." ++ name)
    (site : r.site g.point = some (fn, k))
    (resolved : (r.states fn k).resolve ⟨.binding name, raw⟩ = some (.path ⟨.binding name, []⟩))
    (place : a.place = Place.binding g.act name) :
    InstalledLayer c r env ms j st g (y, 0) t n s x a := by
  obtain ⟨_, _, _, batch⟩ := at_.batch
  obtain ⟨inRange, atIndex⟩ := List.getElem?_eq_some_iff.mp index
  obtain ⟨_, _, _, _, _, _, _, _, args⟩ :=
    arguments (caller := g.act) at_.1 found form inRange (by rw [atIndex]; exact called)
  rw [atIndex] at args
  have bound : (bindArgs {} (y, 0) entry.2).root? (.binding (y, 0) ("%arg." ++ name)) =
      some (.ref (Place.binding g.act name)) := by
    refine Launch.bindSuffix {} (y, 0) [] entry.2 _ _ input ?_
    intro arg listed key
    rw [args] at listed
    rcases List.mem_append.mp listed with own | captured
    · unfold memberBindings at own
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp own
      have same : m = name := (String.append_right_inj "%arg.").mp key
      rw [same]
    · exact (fresh arg captured key).elim
  have plain := plainName_append (w := "%arg.") (by decide +kernel) (by decide +kernel) name
  have installed : (ms (j+1)).store.root? (.binding (y, 0) ("%arg." ++ name)) =
      some (.ref (Place.binding g.act name)) := by
    have saved := (batch.entry i entry index).2.2.2 _ plain
    have actor : y = g.origin ++ [((ms j).counts g.origin).started + i] := at_.2.1
    rw [actor] at bound ⊢
    exact saved.trans bound
  have identity : MemberSelections.renamed id (.one (Place.binding g.act name)) =
      .one (Place.binding g.act name) := by
    simp [MemberSelections.renamed, Place.renamed_id]
  refine layerAt (names := id) (l := .path ⟨.binding name, []⟩) (sel := .one (Place.binding g.act name))
    (q := Place.binding g.act name) at_ run refs begins jp lt made below ordinary empty index bound
    installed .self rfl site resolved (.inl rfl) ?_ ?_ ?_
  · rw [Store.renamed_id] <;> rfl
  · rw [identity]
    cases a.writes <;> exact List.mem_singleton.mpr rfl
  · rw [place]
    exact ov_covers_refl _

#print axioms callLayer
end Layer

#print axioms launchOfWrapper

end Kernel.CallProof.WrapperInput

namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] {prog : Prog T K} {c : Started SiteCode} {env : Env}
  {r : Realization T SourcePt} {ms : Nat → Machine SourcePt} {p : Nat}

/-- The operand behind one access of an activation that a launch gave its
inputs. The entry carries a named input at the home its role gives, and the
launch store selects through that name a place covering the access. -/
def InputOperand (r : Realization T SourcePt) (ms : Nat → Machine SourcePt) (j : Nat)
    (g : Frame SourcePt) (child : ActId) (entry : SourcePt × Launch.Args) (a : Access) : Prop :=
  ∃ name d names fn i raw, InputRole entry.1 g child d name names ∧
    (bindArgs {} child entry.2).root? (.binding child ("%arg." ++ name)) = some (.ref (Place.binding d name)) ∧
    r.site g.point = some (fn, i) ∧
    ∃ steps : List (StepR T), ∃ l : Loc T, ∃ sel q,
    let tc := (r.states fn i).tc
    let whole : Loc T := .path ⟨.binding name, steps⟩
    (r.states fn i).resolve ⟨.binding name, raw⟩ = some whole ∧
    (l = whole ∨ a.writes = false ∧ l ∈ whole.positionReads tc) ∧
    l.duringCall.select tc (r.val (ms j) g) ((ms j).store.renamed names) g.act (r.targets (ms j) g) = some sel ∧
    q ∈ (MemberSelections.renamed names sel).accessed a.writes ∧ q.covers a.place = true

/-- What a passed access of an activation that is not a function's still owes:
the operand that the launch named, or the binding by which the activation
borrowed the place as it began.
The launch and its index are given. They come from the execution, as do the
first turn and the absence of saved formals, for both schedules. -/
def WrapperOperands (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a j z st g A, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    ¬ PassedHandBack c r env ms t n s x a →
    BeginsAt c env (ms j) z st g (ms (j + 1)) A → j < p →
    BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
    ¬ FunctionAt c env ms p A →
    (∀ entries cells next y i entry, WrapperInput.InstalledAt c env ms p j st g entries cells next y i →
      entries[i]? = some entry → A = (y, 0) →
        InputOperand r ms j g A entry a ∨ ∃ key, LentBy ms j (t + 1) A key a.place) ∧
    ParentPath prog c r env ms p j t s x g a

theorem WrapperOperands.inputs {ty : SourceTyping} (callee : CalleeRows.Inputs c ty)
    (run : RunTo c env ms p) (refs : ReferencesKept c env prog r ms p)
    (operands : WrapperOperands prog c env r ms p) : WrapperInputs prog c r env ms p := by
  intro t n s x a j z st g A lt made named ordinary begins jp below passed wrapper
  obtain ⟨owed, path⟩ := operands t n s x a j z st g A lt made named ordinary begins jp below passed wrapper
  obtain ⟨entries, cells, next, y, i, entry, _, _, at_, index, rfl, empty, _, _⟩ :=
    WrapperInput.launchOfWrapper run begins jp wrapper
  refine ⟨?_, path⟩
  rcases owed _ _ _ _ _ _ at_ index rfl with
    ⟨name, d, names, fn, k, raw, role, bound, site, steps, l, sel, q, resolved, hit, select, mem, covers⟩ | ⟨key, lent⟩
  case inr => exact WrapperInput.lentAt run refs begins jp lt made below ordinary wrapper lent
  obtain ⟨_, _, _, batch⟩ := at_.batch
  have plain := plainName_append (w := "%arg.") (by decide +kernel) (by decide +kernel) name
  have installed : (ms (j+1)).store.root? (.binding (y, 0) ("%arg." ++ name)) =
      some (.ref (Place.binding d name)) := by
    have saved := (batch.entry i entry index).2.2.2 _ plain
    have actor : y = g.origin ++ [((ms j).counts g.origin).started + i] := at_.2.1
    rw [actor] at bound ⊢
    exact saved.trans bound
  have home : HandBackPath c env ms j d g.act ∧ names (.binding g.act name) = .binding d name := by
    rcases role with ⟨_, rfl, rfl⟩ | ⟨_, _, _, home, _, rfl⟩
    · exact ⟨.self, rfl⟩
    have back := HandBackHomes.startHome callee (run.before (Nat.le_of_lt jp)) begins.running name
    rw [home] at back
    exact ⟨back, by simp [swapOwner, home]⟩
  exact WrapperInput.layerAt at_ run refs begins jp lt made below ordinary empty index bound installed
    home.1 home.2 site resolved hit select mem covers

#print axioms WrapperOperands.inputs

/-- The launch reading used for the listing gives the same operand, or the
binding by which the member borrowed the place. -/
theorem MemberLaunch.operand {view : LaunchReading SourcePt Q T} {j t : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {entries : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    {y : StrandId} {k : MemberKey} {a : Access}
    (L : MemberLaunch c env ms p j st g entries cells next y k)
    (route : InstalledRoute c env r view ms j t g y k.index (entries[k.index]'L.index) cells a) :
    InputOperand r ms j g (y, 0) (entries[k.index]'L.index) a ∨ ∃ key, LentBy ms j (t + 1) (y, 0) key a.place := by
  obtain ⟨_, _, name, d, names, fn, i, root, whole, l, _, bound, source, site,
    ⟨raw, steps, shape, resolved, _, path⟩, sel, select, q, mem, covers⟩ := route
  rcases source with ⟨rfl, role, _⟩ | ⟨_, lent⟩
  · subst shape
    exact .inl ⟨name, d, names, fn, i, raw, role, bound, site, steps, l, sel, q, resolved, path, select, mem, covers⟩
  · exact .inr lent

#print axioms MemberLaunch.operand

end Kernel.CallProof
