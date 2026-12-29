import Whitefoot.SafetyProof.FirstHost
import Whitefoot.CallProof.CopyOrigins
import Whitefoot.PremiseFormsProof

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
