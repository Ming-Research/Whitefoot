module

public import Whitefoot.SafetyProof.FirstHost
public import Whitefoot.CallProof.CopyOrigins
public import Whitefoot.PremiseFormsProof

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

private theorem boundNoWork (a : ActId) (args : Launch.Args)
    (free : ∀ x ∈ args, x.2.releaseWork = false) (name : String) (v : Held)
    (found : (bindArgs {} a args).root? (.binding a name) = some v) :
    v.releaseWork = false := by
  suffices ∀ t : Store, (t.root? (.binding a name) = some v → v.releaseWork = false) →
      (args.foldl (fun z x => z.setRoot (.binding a x.1) (some x.2)) t).root? (.binding a name) =
        some v → v.releaseWork = false from
    this (({} : Store).beginActivation a) (by intro h; cases h) found
  clear found
  induction args with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro t prior
    rw [List.foldl_cons]
    apply ih (fun z hz => free z (List.mem_cons_of_mem _ hz))
    by_cases eq : name = x.1
    · rw [eq, Store.root?_setRoot_same]
      intro h
      rw [← Option.some.inj h]
      exact free x List.mem_cons_self
    · rw [Store.root?_setRoot_ne _ _ _ _ (by simp [eq])]
      exact prior

/-- An installed copy belongs to the redirect list even if its initial
value owns storage. Returning the member leaves those copies for the join. -/
private theorem copyListed (s o : StrandId) (cs : List Cell) (r : StrandReach)
    (d : Nat) (e : SourcePt × Launch.Args) (x : String × Held) (mem : x ∈ Launch.copies cs) :
    Place.binding (o ++ [d], 0) x.1 ∈ (Launch.childStrand s o cs r d e).redirect.map Prod.snd := by
  obtain ⟨⟨i, cl⟩, listed, h⟩ := List.mem_filterMap.mp mem
  change cl.initialCopy.map (fun v => (copyName i, v)) = some x at h
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
  refine List.mem_map.mpr ⟨(cl.places, copyPlace (o ++ [d], 0) i), ?_, rfl⟩
  exact List.mem_append_left _ (List.mem_map.mpr ⟨(i, cl), listed, rfl⟩)

private theorem heldBinding {t : Store} {a : ActId} {copies : List Place} {v : Held}
    (nd : (t.roots.map Prod.fst).Nodup) (held : v ∈ t.held a copies) :
    ∃ name, t.root? (.binding a name) = some v ∧ Place.binding a name ∉ copies := by
  obtain ⟨⟨root, h⟩, mem, kept⟩ := List.mem_filterMap.mp held
  cases root <;> try cases kept
  rename_i act name
  change (if act == a && !copies.any (·.root == Root.binding act name) then some h else none) =
    some v at kept
  split at kept
  · rename_i test
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at test
    obtain ⟨rfl, skip⟩ := test
    cases kept
    refine ⟨name, Store.root?_of_mem nd mem, fun hit => ?_⟩
    have no := List.any_eq_false.mp skip _ hit
    simp [Place.binding] at no
  · cases kept

theorem Edge.emptyReturn {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {m u b : Machine SourcePt} {s y : StrandId}
    {child : Strand SourcePt} {f : Frame SourcePt} {k : MemberKey}
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f]) :
    ∀ v ∈ b.store.held f.act (child.redirect.map Prod.snd), v.releaseWork = false := by
  have nd := (reachableWellFormed _ _ _ _ _ (edge.reached.tail (s := .strand s) edge.step)).2.1
  obtain ⟨ms,p,j,run,last,lt,cut,post⟩ := edge.history
  subst u
  obtain ⟨_,st,g,es,cs,q,_,L,batch⟩ := edge.indexed ms p j run last lt rfl post
  obtain ⟨_,_,made,_⟩ := batch.source
  have chosen := List.getElem?_eq_getElem L.index
  have found := (batch.batch.children k.index _ chosen).2
  rw [L.id] at lookup
  have same := Option.some.inj (lookup.symm.trans found)
  rw [same] at frames
  have frame := (List.cons.inj frames).1
  rw [same, ← frame]
  intro v held
  obtain ⟨name, actual, skip⟩ := heldBinding nd held
  have off : ∀ x ∈ Launch.copies cs, x.1 ≠ name := by
    intro x hx eq
    subst name
    exact skip (copyListed st.id g.origin cs st.reach
      (((ms j).counts g.origin).started + k.index) (es[k.index]'L.index) x hx)
  have args := batch.batch.installed.argsAll k.index _ chosen name off
  exact boundNoWork _ _ (argNoWork made _ (List.getElem_mem L.index)) _ _ (args.symm.trans actual)

variable {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {m u b : Machine SourcePt} {s y : StrandId}
    {child : Strand SourcePt} {f : Frame SourcePt} {k : MemberKey}

/-- A row can remove bindings or replace them. Only values absent from
the original held list need a new release check. -/
theorem Edge.returnWork
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {t : Store} (fresh : ∀ v ∈ t.held f.act (child.redirect.map Prod.snd),
      v ∉ b.store.held f.act (child.redirect.map Prod.snd) → v.releaseWork = false) :
    (t.held f.act (child.redirect.map Prod.snd)).any Held.releaseWork = false := by
  apply StrandLocal.any_eq_false_of
  intro v hv
  by_cases old : v ∈ b.store.held f.act (child.redirect.map Prod.snd)
  · exact edge.emptyReturn lookup frames v old
  · exact fresh v hv old

/-- An inherited copy can change the path, but its root is still a binding. -/
theorem Edge.reachedBinding
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) {p : Place}
    (root : ∃ a name, p.root = .binding a name) :
    ∃ act name, (child.reached p).root = .binding act name := by
  obtain ⟨a, name, binding⟩ := root
  have copies := copy_origins (edge.reached.tail (s := .strand s) edge.step) child
    (List.mem_of_find?_eq_some lookup)
  unfold Strand.reached Place.redirectBy
  rw [Strand.reach_redirect]
  cases hit : child.redirect.find? (fun (c, _) => c.covers p) with
  | none => exact ⟨a, name, binding⟩
  | some pair =>
    obtain ⟨cell, dst⟩ := pair
    obtain ⟨z, i, _, eq, _⟩ := copies.owner _ (List.mem_of_find?_eq_some hit)
    change dst = copyPlace (z.id, 0) i at eq
    subst dst
    exact ⟨(z.id, 0), copyName i, rfl⟩

/-- Every joining record came from a source launch or a join with no
cells. This also covers records retained while the children run. -/
private theorem singleCells {code : Started SiteCode} {m : Machine SourcePt}
    (reach : Reaches code env (Machine.start code) m) :
    ∀ id st, m.strand? id = some st → ∀ ids cells next, st.mode = .joining ids cells next →
      ∀ cl ∈ cells, cl.elements = none := by
  refine reaches_invariant (fun a => ∀ id st, a.strand? id = some st →
    ∀ ids cells next, st.mode = .joining ids cells next → ∀ cl ∈ cells, cl.elements = none)
    ?_ ?_ reach
  · intro id st look ids cells next mode
    rw [(SerialJoins.start_strand look).1] at mode
    cases mode
  intro a d src past ih step id st look ids cells next mode cl mem
  rcases SerialJoins.records past step look with same | ⟨x, rfl, here, _, entered⟩ |
      ⟨_, _, _, never⟩ | ⟨run, _⟩
  · exact ih id st same ids cells next mode cl mem
  · rcases entered ids cells next mode with ⟨_, kept⟩ |
      ⟨run, idle, _, _, frame, fs, t, evs, ctl, frames, row, how⟩
    · exact ih _ x here ids cells next (kept.symm.trans mode) cl mem
    rcases how with ⟨rfl, _⟩ | ⟨entries, rfl, _⟩
    · cases mem
    have site : AtSite code.code a x frame entries cells next :=
      ⟨Lineage.lookupSelf here, idle, run, ⟨fs, frames⟩, t, evs, row⟩
    exact (SiteCode.binding_cell site mem).2
  · exact (never ids cells next mode).elim
  · cases run.symm.trans mode

private theorem singleRedirects {code : Started SiteCode} {m : Machine SourcePt}
    (reach : Reaches code env (Machine.start code) m) :
    ∀ z ∈ m.strands, ∀ e ∈ z.redirect, e.1.elements = none := by
  refine reaches_invariant (fun a => ∀ z ∈ a.strands, ∀ e ∈ z.redirect, e.1.elements = none)
    ?_ ?_ reach
  · intro z hz
    cases List.mem_singleton.mp hz
    simp
  intro a d src past ih step z hz e he
  rcases HeldLive.stepRecords step with ⟨x, X, get, _, now, fol, all⟩ | same
  · have prior := ih x (List.mem_of_find?_eq_some get)
    rcases all z hz with was | rfl | born
    · exact ih z was e he
    · rw [fol.same.redirect] at he
      exact prior e he
    rcases born.layer with empty | ⟨ids, cells, next, mode, shape⟩
    · simp [empty] at he
    rw [ReplayPlaces.redirectOf, fol.same.redirect] at shape
    rw [shape] at he
    rcases List.mem_append.mp he with fresh | old
    · obtain ⟨i, hi, rfl⟩ := (JoinProtection.inLayer (z := z.id) (cells := cells)).mp fresh
      exact singleCells (past.tail step) _ X now ids cells next mode _ (List.getElem_mem hi)
    · exact prior e old
  · rw [same] at hz
    exact ih z hz e he

/-- Unlike a general machine redirect, a source redirect never adds a
family payload path to a whole binding. -/
theorem reachedWholeBinding {code : Started SiteCode}
    (reach : Reaches code env (Machine.start code) b)
    (lookup : b.strand? y = some child) (a : ActId) (x : String) :
    ∃ act name, child.reached (Place.binding a x) = Place.binding act name := by
  have mem := List.mem_of_find?_eq_some lookup
  unfold Strand.reached Place.redirectBy
  rw [Strand.reach_redirect]
  cases hit : child.redirect.find? (fun (c, _) => c.covers (Place.binding a x)) with
  | none => exact ⟨a, x, rfl⟩
  | some pair =>
    obtain ⟨cell, dst⟩ := pair
    have here := List.mem_of_find?_eq_some hit
    have one : cell.elements = none := singleRedirects reach child mem _ here
    obtain ⟨z, i, _, eq, _⟩ := (copy_origins reach child mem).owner _ here
    change dst = copyPlace (z.id, 0) i at eq
    subst dst
    refine ⟨(z.id, 0), copyName i, ?_⟩
    have suffix : (cell.below (Place.binding a x)).getD [] = [] := by
      unfold CellPlaces.below
      split <;> simp [one, Place.binding]
    change Place.mk (Root.binding (z.id, 0) (copyName i))
      ([] ++ (cell.below (Place.binding a x)).getD []) = _
    exact congrArg (fun path => Place.mk (.binding (z.id, 0) (copyName i)) path)
      ((List.nil_append _).trans suffix)

theorem Edge.wholeBinding
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (a : ActId) (x : String) :
    ∃ act name, child.reached (Place.binding a x) = Place.binding act name := by
  exact reachedWholeBinding (edge.reached.tail (s := .strand s) edge.step) lookup a x

/-- A write back to this activation either targets a copy, which the
join owns, or puts back the value read from the very same binding. -/
private theorem handWrite {own owner a : ActId} {n x : String} {t : Store} {v : Held}
    (read : t.get? (child.reached (.binding own n)) = some v)
    (dest : child.reached (.binding owner n) = Place.binding a x) :
    ∀ h ∈ (t.setRoot (.binding a x) (some v)).held own (child.redirect.map Prod.snd),
      h ∈ t.held own (child.redirect.map Prod.snd) := by
  intro h held
  obtain ⟨pair, mem, kept⟩ := List.mem_filterMap.mp held
  apply List.mem_filterMap.mpr
  refine ⟨pair, ?_, kept⟩
  change pair ∈ (Root.binding a x, v) :: t.roots.filter (·.1 != Root.binding a x) at mem
  rcases List.mem_cons.mp mem with rfl | old
  · change (if a == own && !(child.redirect.map Prod.snd).any (·.root == Root.binding a x)
      then some v else none) = some h at kept
    split at kept
    · rename_i test
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at test
      obtain ⟨same, skip⟩ := test
      subst own
      have miss : Place.binding owner n = Place.binding a x := by
        unfold Strand.reached Place.redirectBy at dest
        rw [Strand.reach_redirect] at dest
        cases hit : child.redirect.find? (fun (c, _) => c.covers (Place.binding owner n)) with
        | none => rw [hit] at dest; exact dest
        | some pair =>
          obtain ⟨cell, copy⟩ := pair
          rw [hit] at dest
          have no := List.any_eq_false.mp skip copy
            (List.mem_map.mpr ⟨(cell, copy), List.mem_of_find?_eq_some hit, rfl⟩)
          have eq : copy.root = Root.binding a x := congrArg Place.root dest
          simp [eq] at no
      have roots : Root.binding owner n = Root.binding a x := congrArg Place.root miss
      cases roots
      rw [dest] at read
      exact ov_root?_mem read
    · cases kept
  · exact (List.mem_filter.mp old).1

private theorem handBackHeld (w : MemberAt) (own : ActId)
    (whole : ∀ a n, ∃ act name, child.reached (.binding a n) = Place.binding act name)
    {t : Store} {events : List RowEvent} {vs : List Owned} (names : List String) :
    ∀ store acc, execRow child.reach (Row.handBackEach (P := SourcePt) own (w.owner own) names) store acc = .ok t events (.ret vs) →
      ∀ h ∈ t.held own (child.redirect.map Prod.snd),
        h ∈ store.held own (child.redirect.map Prod.snd) := by
  induction names with
  | nil =>
    intro store acc ran
    simp only [Row.handBackEach, execRow] at ran
    cases ran
    exact fun _ h => h
  | cons n ns ih =>
    intro store acc ran
    rw [Row.handBackEach] at ran
    simp only [execRow] at ran
    split at ran
    · rename_i v _ read
      split at ran
      · exact ih _ _ ran
      · simp only [execRow] at ran
        split at ran
        · rename_i next _ put
          obtain ⟨a, x, dest⟩ := whole (w.owner own n) n
          change store.put (child.reached (.binding (w.owner own n) n)) (some v) = some next at put
          rw [dest] at put
          change some (store.setRoot (.binding a x) (some v)) = some next at put
          cases put
          intro h mem
          exact handWrite (child := child) (own := own) (n := n) read dest h (ih _ _ ran h mem)
        · cases ran
    · cases ran

theorem Edge.returnHeld
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (checks : WaitPoints.Checks (R.code src) (R.typing src))
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {vs : List Owned} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      b.store (.finish (.ret vs)) t events) :
    vs = [] ∧ ∀ h ∈ t.held f.act (child.redirect.map Prod.snd),
      h ∈ b.store.held f.act (child.redirect.map Prod.snd) := by
  obtain ⟨empty, shape⟩ := edge.returnShape checks tells lookup frames path
  refine ⟨empty, ?_⟩
  rcases shape with rfl | ⟨w, _, row⟩
  · exact fun _ h => h
  rw [row] at path
  exact handBackHeld w f.act (edge.wholeBinding lookup)
    (w.bound.filter fun n => (Place.binding f.act n).outsideCopies) b.store []
    ((CutRow.path_runs path).trans (by rw [execRow]))

/-- A scope release from a binding still reaches a binding on a hit,
including an inherited redirect. -/
theorem Edge.releaseBinding
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) {p : Place}
    (root : ∃ a name, p.root = .binding a name) :
    ({kind := .consume, place := child.reached p} : Access).admitted child.writes = true := by
  obtain ⟨_, _, binding⟩ := edge.reachedBinding lookup root
  simp [Access.admitted, binding]

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.Edge.returnWork
#print axioms Kernel.MemberEntry.Edge.releaseBinding

#print axioms Kernel.MemberEntry.Edge.emptyReturn

#print axioms Kernel.MemberEntry.Edge.wholeBinding
#print axioms Kernel.MemberEntry.Edge.returnHeld
