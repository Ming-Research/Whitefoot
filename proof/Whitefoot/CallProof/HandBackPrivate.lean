import Whitefoot.CallProof.HandBackRetention
import Whitefoot.CallProof.HandBackHomes
import Whitefoot.CallProof.MemberRedirect
import Whitefoot.LaunchViewsProof
import Whitefoot.ConcurrencyProof.MemberBeside
import Whitefoot.ConcurrencyProof.Redirects

/-! Redirect sources precede the strand that receives them. In
particular a private binding in its running frame is read directly. -/

namespace Kernel.CallProof.HandBackPrivate

open Lineage

variable {c : Started SiteCode} {env : Env} {last : Machine SourcePt}

/-- An inherited redirect cannot acquire a source in a descendant. -/
private def Above (z : Strand SourcePt) : Prop :=
  ∀ e ∈ z.redirect, ∀ a key, e.1.root = .binding a key → ¬ z.id <+: a.1

private theorem above (preserves : Preserves c env last)
    (reach : Reaches c env (Machine.start c) last) :
    ∀ z ∈ last.strands, Above z := by
  suffices Reaches c env last last → ∀ z ∈ last.strands, Above z from this (.refl _)
  refine reaches_invariant (fun m => Reaches c env m last → ∀ z ∈ m.strands, Above z)
    ?_ ?_ reach
  · intro _ z hz
    cases List.mem_singleton.mp hz
    simp [Above, Machine.start, Machine.startAt]
  intro m n src past ih step rest z hz
  have earlier := ih (.step _ _ _ _ step rest)
  rcases HeldLive.stepRecords step with ⟨x, X, get, _, found, fol, all⟩ | same
  · have prior := earlier x (List.mem_of_find?_eq_some get)
    rcases all z hz with was | rfl | born
    · exact earlier z was
    · unfold Above
      rw [fol.same.id, fol.same.redirect]
      exact prior
    intro e mem act key root under
    rcases born.layer with empty | ⟨ids, cells, next, mode, shape⟩
    · rw [empty] at mem
      cases mem
    have pre := (MemberBeside.ownerOf past get).under
    simp only [Machine.originOf, get] at pre
    rw [← foundId get] at pre
    obtain ⟨i, child⟩ := born.child
    have below : x.id <+: z.id := chain pre ⟨[i], child.symm⟩
    rw [shape, reachRedirect, fol.same.redirect] at mem
    rcases List.mem_append.mp mem with fresh | old
    · obtain ⟨j, hj, rfl⟩ := (JoinProtection.inLayer (z := z.id) (cells := cells)).mp fresh
      have state := preserves.state (m := n) ⟨past.tail step, rest⟩
      have sound := state.sound X (by rw [foundId found]; exact found)
      have localCell := (sound.joining ids cells next mode).2 cells[j] (List.getElem_mem hj)
      have priorPart := chain under (localCell act key root)
      have live : Present n z.id :=
        ⟨z, strand?_of_nodup (strandIds_nodup (past.tail step)) hz⟩
      have back := sound.owner.longest z.id live priorPart
      rw [fol.same.id] at back
      have small := lengthLe back
      have large := lengthLe pre
      simp only [child, List.length_append, List.length_cons, List.length_nil] at small
      omega
    · exact prior e old act key root (chain below under)
  · rw [same] at hz
    exact earlier z hz

/-- No member access coverage or joint induction conclusion is needed
to establish the address used by the private read. -/
theorem direct {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (rows : RowsStayLocalIn c env last) (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env)
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (running : RunningFrame c env last s st f) (key : String) :
    st.reached (Place.binding f.act key) = Place.binding f.act key := by
  obtain ⟨reach, live, look, _, _, rest, frames⟩ := running
  have preserves : Preserves c env last := by
    apply preservesOfRows rows live
    intro m n z turn mode pending run
    exact turn.row rows sites permitted (Lineage.controls c env live) mode pending run
  have state := preserves.state ⟨reach, .refl _⟩
  have sound := state.sound st (by rw [foundId look]; exact look)
  have frame := sound.stack.frame f (by rw [frames]; exact List.mem_cons_self)
  have under : st.id <+: f.act.1 := by rw [frame.origin]; exact frame.owner.under
  unfold Strand.reached Place.redirectBy
  rw [reachRedirect]
  split
  · rename_i cl copy found
    have cover : cl.covers (Place.binding f.act key) = true := List.find?_some found
    obtain ⟨q, sub, part, hit⟩ := (CellPlaces.covers_iff _ _).mp cover
    have root := (ov_covers_iff.mp hit).1.trans part.root
    exact (above preserves reach st (List.mem_of_find?_eq_some look) (cl, copy)
      (List.mem_of_find?_eq_some found) f.act key root.symm under).elim
  · rfl

/-- Connect the direct read of the active member to retention. The
remaining value evidence is at row entry for the receiving name only. -/
theorem retained {Q T : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {r : Realization T SourcePt} {ms : Nat → Machine SourcePt}
    {p t n : Nat} {s : StrandId} {x A d : ActId} {a : Access} {key : String}
    (rows : RowsStayLocalIn c env (ms t)) (sites : SitesFaithfulIn c J V den env (ms t))
    (permitted : PermittedChoice J V env)
    (back : PassedHandBack c r env ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (below : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    (dest : a.place = Place.binding d key)
    (selected : ∀ v, (ms t).store.root? (.binding x key) = some v → ∃ z, v.sel? = some z) :
    (ms (t+1)).store.holdsReference a.place.root = true := by
  refine back.retainedBinding run lt made below passed dest ?_ selected
  intro st look
  obtain ⟨strand, fr, _, _, _, _, _, _, cut, act, _⟩ := back
  have same := Option.some.inj (look.symm.trans cut.running.2.2.1)
  subst strand
  rw [← act]
  exact direct rows sites permitted cut.running key

/-- Restrict the producer search to the interval after installation.
An equal rewrite may change the last log entry without changing the
selection. No reference record is assumed for an arbitrary value. -/
theorem selectedSince {ms : Nat → Machine SourcePt} {j t : Nat} {x : ActId}
    {key : String} {v : Held} (run : RunTo c env ms t) (early : j < t)
    (get : (ms t).store.root? (.binding x key) = some v)
    (initial : (ms (j+1)).store.root? (.binding x key) = some v → ∃ z, v.sel? = some z)
    (changed : ∀ i, j < i → i < t → ∀ src, stepAt c env (ms i) src = some (ms (i+1)) →
      (ms i).store.root? (.binding x key) ≠ some v →
      (∀ k, i < k → k ≤ t → (ms k).store.root? (.binding x key) = some v) →
      ∃ z, v.sel? = some z) : ∃ z, v.sel? = some z := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases first : j = t
    · subst t
      exact initial get
    have before : j < t := by omega
    by_cases old : (ms t).store.root? (.binding x key) = some v
    · apply ih (run.before (Nat.le_succ t)) before old
      intro i after lt src step different kept
      apply changed i after (Nat.lt_succ_of_lt lt) src step different
      intro k later le
      rcases Nat.eq_or_lt_of_le le with eq | prior
      · exact eq.symm ▸ get
      · exact kept k later (Nat.le_of_lt_succ prior)
    · obtain ⟨src, step⟩ := run.2 t (Nat.lt_succ_self t)
      apply changed t before (Nat.lt_succ_self t) src step old
      intro k later le
      have eq : k = t+1 := Nat.le_antisymm le later
      exact eq.symm ▸ get

#print axioms selectedSince

/-- Specialize at the actual return turn, using the launch reading for
that prefix. Only a subsequent change of the returned value requires
a classification from the producer of that change. -/
theorem retainedAt {Q T : Type} [DecidableEq T] {J : Judges Q}
    {view : LaunchReading SourcePt Q T} {ty : SourceTyping}
    {r : Realization T SourcePt} {ms : Nat → Machine SourcePt}
    {p t n : Nat} {s : StrandId} {x A : ActId} {a : Access}
    (inputs : CalleeRows.Inputs c ty)
    (places : RowsNameTheirPlaces (P := SourcePt) c env)
    (redirects : RedirectInputs c env J view)
    (run : RunTo c env ms p) (lt : t < p) (free : ∀ i, i < t → ¬ Race (ms i).trace)
    (made : MadeAt ms t n s x a) (back : PassedHandBack c r env ms t n s x a)
    (below : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    (identify : ∀ s st fr name owner names store events n a now,
      HandBackAt c r env ms t n s st fr name owner names store events a now →
      ∃ w : MemberAt, fr.point.caller = some (.member w) ∧ fr.point.phase = memberReturnPhase)
    (classify : ∀ st fr (w : MemberAt) f outside key,
      RunningFrame c env (ms t) s st fr → fr.act = x →
      fr.point.caller = some (.member w) → fr.point.phase = memberReturnPhase →
      c.code.hasMember w = true → c.code.base.source.fn? w.fn = some f →
      w.bound = boundRefs f w.region outside → key ∈ w.bound →
      a.place = Place.binding (w.owner x key) key →
      ∀ j s₀ st₀ g, BeginsAt c env (ms j) s₀ st₀ g (ms (j+1)) x →
      ∀ v i, j < i → i < t → ∀ src, stepAt c env (ms i) src = some (ms (i+1)) →
      (ms i).store.root? (.binding x key) ≠ some v →
      (∀ k, i < k → k ≤ t → (ms k).store.root? (.binding x key) = some v) →
      ∃ z, v.sel? = some z) :
    (ms (t+1)).store.holdsReference a.place.root = true := by
  have occurrence := back
  obtain ⟨_, _, _, owner, _, _, _, _, _, _, key, _, _, _, _, dest⟩ := occurrence
  have off : ¬ BegunFrom c env ms p A (owner key) :=
    fun h => passed.not_own (congrArg Place.root dest) h
  obtain ⟨st, fr, w, f, outside, active, act, role, phase, placed, fn, bound, mem, same, plainName,
    j, early, s₀, st₀, g, begins, initial⟩ :=
    HandBackHomes.receiverInitial inputs (run.before (Nat.le_of_lt lt)) identify back dest
  have different : w.owner x key ≠ x := fun eq => off ((same.symm.trans eq).symm ▸ below)
  have selected : ∀ v, (ms t).store.root? (.binding x key) = some v → ∃ z, v.sel? = some z := by
    intro v get
    exact selectedSince (run.before (Nat.le_of_lt lt)) early get (initial key different plainName v)
      (classify st fr w f outside key active act role phase placed fn bound mem
        (by rw [same]; exact dest) j s₀ st₀ g begins v)
  cases t with
  | zero => omega
  | succ i =>
    have reach := run.started (show i ≤ p by omega)
    obtain ⟨src, step⟩ := run.2 i (by omega)
    have safe := free i (Nat.lt_succ_self i)
    have sites : SitesFaithfulIn c J (viewsAt c view.views (ms (i+1)))
        (denotesAt c env (launchDenotes view) (ms (i+1))) env (ms (i+1)) :=
      ⟨redirects.fits _ _ _ reach safe step, redirects.waits _ _ _ reach safe step⟩
    exact retained (places _ _ _ reach safe step) sites
      (LaunchViews.permittedChoice_viewsAt redirects.permitted (reach.tail step))
      back run lt made below passed dest selected

#print axioms retainedAt
#print axioms direct
#print axioms retained

end Kernel.CallProof.HandBackPrivate
