import Whitefoot.DescribeProof.MemberRunNames
import Whitefoot.DescribeProof.MemberSavedPrefix

/-!
# The binding seen by a newly running statement

The private inputs precede the saved values. Any occurrence of the
requested name in the saved suffix gives the same answer, even if a name
occurred twice. An inherited name still uses the old slot. For a declaration
not yet bound, a fresh empty slot can stand for an empty old one.
-/

namespace Kernel.DescribeProof.MemberStacks

open MemberInputs

private theorem foldSlot (own : ActId) (n : String) (expected : Option Held) (args : Launch.Args)
    (agree : ∀ a ∈ args, a.1 = n → expected = some a.2) (t : Store)
    (start : n ∉ args.map Prod.fst → t.root? (.binding own n) = expected) :
    (args.foldl (fun st a => st.setRoot (.binding own a.1) (some a.2)) t).root? (.binding own n) = expected := by
  induction args generalizing t with
  | nil => exact start (by simp)
  | cons a args ih =>
    rw [List.foldl_cons]
    refine ih (fun z hz => agree z (List.mem_cons_of_mem _ hz)) _ ?_
    intro absent
    by_cases same : a.1 = n
    · rw [same, Store.root?_setRoot_self]
      exact (agree a List.mem_cons_self same).symm
    · rw [Store.root?_setRoot_other _ _ (fun eq => same (Root.binding.inj eq).2.symm)]
      exact start (by simp [Ne.symm same, absent])

theorem seenSlot {inside : Option MemberAt} {act : ActId} {ns : List String}
    {n : String} (mem : n ∈ ns) :
    (seenNames inside act ns).lookup n = some (homeIn inside act n) := by
  induction ns with
  | nil => cases mem
  | cons x xs ih =>
    by_cases eq : n = x
    · subst x
      simp [seenNames, List.lookup]
    · simpa only [seenNames, List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using
        ih ((List.mem_cons.mp mem).resolve_left eq)

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {s : StrandId}
  {f g : Frame SourcePt} {x : Strand SourcePt} {fs : Frames} {site : SourceSite}
  {fn : SourceFn} {es : Launch.Entries SourcePt} {next : SourcePt}
  {j : Nat} {e : SourcePt × Launch.Args} {w : MemberAt}

theorem RunTurn.arguments (turn : RunTurn b env m u s f g x fs site fn es next)
    (atIndex : es[j]? = some e) (inside : e.1.inside = some w) :
    e.2 = w.inputs ++ g.point.refs ∧
    (∀ n ∈ w.given, n ∈ g.point.refs.map Prod.fst) ∧
    ∃ p ∈ site.positions, ∃ pi, posInfo fn p = some pi ∧
      w = runMember site.fn fn g.point.inside g.act p pi (g.point.refs.map Prod.fst) := by
  obtain ⟨p, hp, made⟩ := SourceCopies.mapM_ok_mem turn.entries e (List.mem_of_getElem? atIndex)
  unfold siteMember at made
  split at made
  · cases made
  rename_i pi info
  split at made
  · cases made
  split at made
  · cases made
  split at made
  · cases made
    cases inside
  cases made
  change ((runMember site.fn fn g.point.inside g.act p pi _).next _).inside = some w at inside
  rw [next_inside] at inside
  cases inside
  exact ⟨rfl, fun _ h => (List.mem_filter.mp h).1, p, hp, pi, info, rfl⟩

theorem RunTurn.slot (turn : RunTurn b env m u s f g x fs site fn es next)
    (reach : Reaches b env (Machine.start b) m) (h : Located b.code m) (copies : Copies.All m)
    (atIndex : es[j]? = some e) (inside : e.1.inside = some w) (n : String)
    (ordinary : ∀ z, "%arg." ++ z ≠ n)
    (source : n ∈ g.point.refs.map Prod.fst ∨
      (w.seen.lookup n = some (homeIn g.point.inside g.act n) ∧ n ∉ w.bound) ∨
      m.store.root? (.binding (homeIn g.point.inside g.act n) n) = none) :
    let own : ActId := (g.origin ++ [(m.counts g.origin).started + j], 0)
    u.store.root? (.binding (w.home own n) n) =
      m.store.root? (.binding (homeIn g.point.inside g.act n) n) := by
  let own : ActId := (g.origin ++ [(m.counts g.origin).started + j], 0)
  let old := homeIn g.point.inside g.act n
  have launch := (Launch.orderedLaunch (Launch.reachedValid reach) turn.running turn.choice turn.step).1
  obtain ⟨args, given, p, _, pi, _, member⟩ := turn.arguments atIndex inside
  have hx := List.mem_of_find?_eq_some turn.running.lookup
  have saved := (copies x hx).saved turn.running.mode turn.running.frames
  have link : w.seen = seenNames g.point.inside g.act (namesOutside fn p pi.here) := by rw [member]; rfl
  dsimp only
  rcases MemberInputs.home (own := own) link n with local_ | inherited
  · rw [local_, launch.argsAll j e atIndex n (by simp), args]
    refine foldSlot own n _ (w.inputs ++ g.point.refs) ?_ _ ?_
    · intro a ha eq
      rcases List.mem_append.mp ha with private_ | ref
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp private_
        exact False.elim (ordinary z.1 eq)
      · subst n
        exact saved a ref
    · intro missing
      have absent : n ∉ g.point.refs.map Prod.fst := by
        intro mem
        exact missing (by rw [List.map_append]; exact List.mem_append_right _ mem)
      rcases source with mem | ⟨seen, unbound⟩ | empty
      · exact False.elim (absent mem)
      · have notGiven : n ∉ w.given := fun mem => absent (given n mem)
        have same : w.home own n = old := by
          simp [MemberAt.home, MemberAt.keeps, notGiven, unbound, seen, old]
        have top : g ∈ x.frames := by rw [turn.running.frames]; exact List.mem_cons_self
        obtain ⟨z, hz, act, _⟩ := ((locations (h.stack x hx) top).2 n).base
        have live := h.inv.alive x hx _ (owned_frame hz)
        rw [act] at live
        change old ∈ m.store.acts at live
        rw [← same, local_] at live
        exact False.elim ((launch.entry j e atIndex).2.1 live)
      · exact empty.symm
  · rw [inherited]
    have top : g ∈ x.frames := by rw [turn.running.frames]; exact List.mem_cons_self
    obtain ⟨z, hz, act, _⟩ := ((locations (h.stack x hx) top).2 n).base
    have live := h.inv.alive x hx _ (owned_frame hz)
    rw [act] at live
    apply installedRoot h (from_ := .strand x.id) turn.step launch
    intro a name eq
    cases eq
    exact h.inv.inv.acts _ live

#print axioms RunTurn.arguments
#print axioms RunTurn.slot

end Kernel.DescribeProof.MemberStacks
