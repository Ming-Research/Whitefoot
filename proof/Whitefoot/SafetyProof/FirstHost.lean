import Whitefoot.SafetyProof.FirstControl

namespace Kernel.MemberEntry

/-- At every possible end of the host's answer the result has a place.
For each further argument the next store is the one that write leaves. -/
def HostSlots (σ : StateSetting) (child : Strand SourcePt) (dest : Place) (result : σ.Ty) :
    List (Place × σ.Ty) → Store → Prop
  | [], t => ∀ v, typedHeld σ (.owned v) result = true → Writable t child.writes dest (.owned v)
  | (p, ty) :: ps, t =>
    (∀ v, typedHeld σ (.owned v) result = true → Writable t child.writes dest (.owned v)) ∧
    ∀ v, typedHeld σ (.owned v) ty = true →
      Writable t child.writes (child.reached p) (.owned v) ∧
      ∀ u, t.put (child.reached p) (some (.owned v)) = some u → HostSlots σ child dest result ps u

theorem HostSlots.deliver {σ : StateSetting} {child : Strand SourcePt} {dest : Place}
    {ty : σ.Ty} {targets : List (Place × σ.Ty)} {t : Store} {values : List Held} {out : Owned}
    (slots : HostSlots σ child dest ty targets t)
    (fit : hostWritesFit σ targets values = true) (result : typedHeld σ (.owned out) ty = true) :
    Destinations child.writes dest (.owned out) (((targets.map Prod.fst).map child.reached).zip values) t := by
  induction targets generalizing t values with
  | nil => exact slots out result
  | cons x xs ih =>
    obtain ⟨p, kind⟩ := x
    obtain ⟨last, next⟩ := slots
    cases values with
    | nil => exact last out result
    | cons h hs =>
      simp only [hostWritesFit, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fit
      obtain ⟨first, rest⟩ := fit
      cases h with
      | owned v =>
        obtain ⟨write, more⟩ := next v first
        exact ⟨write, fun u put => ih (more u put) rest⟩
      | ref | range => cases first

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
  {child : Strand SourcePt} {f : Frame SourcePt}

private theorem Edge.runningFrom
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f]) :
    RunningFrom (R.code src) env (R.startOf src start) b y child f := by
  obtain ⟨ms, p, j, run, last, lt, cut, post⟩ := edge.history
  obtain ⟨_, _, _, _, _, _, _, _, batch⟩ := edge.indexed ms p j run last lt cut post
  obtain ⟨st, _, found, _, _, mode, pending, _⟩ := edge.entry.ready
  have same := Option.some.inj (lookup.symm.trans found)
  subst st
  exact ⟨(reaches_started (c := R.started src start received)).mp
    (edge.reached.tail (s := .strand s) edge.step), batch.batch.running, lookup, pending, mode, [], frames⟩

/-- The original host answers at the reachable birth. Its call number
survives the row even when the row records claims. -/
theorem Edge.hostAt
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (base : R.TrustedBase permits src env start)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {fn args dest ps q t events}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps q)) t events)
    {sig ty written targets} (declared : R.declaration src fn = some (sig, ty, written))
    (selected : hostTargets? (R.setting src) (R.hostArguments src f.point f.act t)
      (((R.setting src).rowWrites sig.fn).map Prod.fst) = some targets)
    (places : targets.map Prod.fst = ps)
    (slots : HostSlots (R.setting src) child (child.reached dest) ty targets t) :
    ControlReady env (b.afterRow child.id t events) (tick child) f (.host fn args false dest ps q) := by
  have answer := base.host.outcomes b y child f t events fn args false dest ps q sig ty written
    (edge.runningFrom lookup frames) ((CutRow.path_runs path).trans (by rw [execRow])) declared
  obtain ⟨v, eq⟩ := answer.2.1
  have typed := answer.2.2.1
  rw [eq] at typed
  simp only [ControlReady, Machine.afterRow_counts, Machine.afterRow_store, eq, ← places]
  exact slots.deliver (answer.1 targets selected) typed

theorem Edge.inputAt
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (base : R.TrustedBase permits src env start)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {dest q t events}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.input dest q)) t events)
    {ty} (declared : R.inputTy src f.point = some ty)
    (slot : ∀ v, typedHeld (R.setting src) (.owned v) ty = true →
      Writable t child.writes (child.reached dest) (.owned v)) :
    ControlReady env (b.afterRow child.id t events) (tick child) f (.input dest q) := by
  obtain ⟨⟨v, eq⟩, typed⟩ := base.host.inputs b y child f t events dest q ty
    (edge.runningFrom lookup frames) ((CutRow.path_runs path).trans (by rw [execRow])) declared
  rw [eq] at typed
  simp only [ControlReady, Machine.afterRow_counts, Machine.afterRow_store, eq]
  exact slot v typed

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.Edge.hostAt
#print axioms Kernel.MemberEntry.Edge.inputAt
