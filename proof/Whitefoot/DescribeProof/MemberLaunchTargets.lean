module

public import Whitefoot.DescribeProof.MemberWrites
public import Whitefoot.DescribeProof.MemberCopies
public import Whitefoot.SourceCopies

/-!
# New targets at sites

A saved value cannot be the first mention of a target. A private
argument can be, but its place is determined by the starter's home.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open MemberInputs FrameReach

variable {b : Started SiteCode} {env : Env} {m u last : Machine SourcePt} {src : StepSource}
  {f : Frame SourcePt} {v : Held} {p : Place} {n : String}

private theorem fromArguments (saved : SavedRefs m.store (homeIn f.point.inside f.act) f.point.refs)
    (hp : p ∈ v.places) (root : p.root = .binding f.act n) (old : ¬ Mentions m (.binding f.act n))
    {w : MemberAt} {ns : List String} (outer : w.outer = outerNames f.point.inside f.act ns)
    {arg : String × Held} (mem : arg ∈ w.inputs ++ f.point.refs) (val : arg.2 = v) :
    homeIn f.point.inside f.act n = f.act := by
  rcases List.mem_append.mp mem with privateArg | copied
  · obtain ⟨name, _, rfl⟩ := input outer privateArg
    subst v
    have one : p ∈ [Place.binding (homeIn f.point.inside f.act name) name] := hp
    cases List.mem_singleton.mp one
    obtain ⟨eq, rfl⟩ := Root.binding.inj root
    exact eq
  · subst v
    exact absurd ⟨_, _, saved arg copied, p, hp, root⟩ old

theorem siteTarget {x : Strand SourcePt} {fs : Frames} (head : x.frames = f :: fs)
    {site : SourceSite} (at_ : b.code.siteAt f.point = some site)
    (saved : SavedRefs m.store (homeIn f.point.inside f.act) f.point.refs)
    (made : FrameReach.FromRow b m x v) (hp : p ∈ v.places) (root : p.root = .binding f.act n)
    (old : ¬ Mentions m (.binding f.act n)) :
    homeIn f.point.inside f.act n = f.act := by
  obtain ⟨g, gs, store, events, control, frames, _, ran, origin⟩ := made
  have same := (List.cons.inj (frames.symm.trans head)).1
  subst g
  have passed : store = m.store → v ∈ control.passes := by
    intro eq
    rcases origin with ⟨q, read⟩ | hv
    · rw [eq] at read
      exact absurd ⟨_, _, read, p, hp, root⟩ old
    · exact hv
  have row : (Code.rowAt b f.point f.act : Row SourcePt) =
      siteRow b.code.base.params b.code.base.source site f.point f.act :=
    RunLaunches.rowAt_site at_ f.act
  rw [row] at ran
  unfold siteRow at ran
  split at ran
  · cases ran
  rename_i body fn
  split at ran
  · split at ran
    rotate_left
    · obtain ⟨eq, _, go, _⟩ := Loop.prepared
        (k := fun refs => {f.point with caller := some (.launch none refs f.point.inside)}) ran
      have hv := passed eq
      rw [go] at hv
      cases hv
    split at ran
    · cases ran
    rename_i ms ok
    split at ran
    · cases ran
    simp only [execRow] at ran
    cases ran
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp (passed rfl)
    obtain ⟨arg, mem, val⟩ := List.mem_map.mp hv
    obtain ⟨pos, _, made⟩ := SourceCopies.mapM_ok_mem ok e he
    unfold siteMember at made
    split at made
    · cases made
    rename_i pi info
    split at made
    · cases made
    split at made
    · cases made
    split at made
    · rename_i called
      have plain : f.point.inside.isNone = true := (Bool.and_eq_true _ _ |>.mp called).1
      cases inside : f.point.inside with
      | none => rfl
      | some w => simp [inside] at plain
    · cases made
      exact fromArguments saved hp root old
        (w := runMember site.fn body f.point.inside f.act pos pi (f.point.refs.map Prod.fst))
        (ns := pi.here) rfl mem val
  · split at ran
    · rename_i pi first _ lower upper refs inside info entered role
      simp only [execRow] at ran
      cases ran
      obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp (passed rfl)
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨arg, mem, val⟩ := List.mem_map.mp hv
      rcases List.mem_cons.mp mem with rfl | mem
      · subst v
        cases hp
      · exact fromArguments saved hp root old
          (w := loopMember site.fn body f.point.inside f.act site.first pi (f.point.refs.map Prod.fst))
          (ns := pi.header.filter (· != loopBinder pi.stmt site.first)) rfl mem val
    · cases ran

theorem introduced (h : Located b.code m) (rows : RowsStayLocalIn b env last)
    (refs : Refs b env m) (reach : Reaches b env (Machine.start b) m)
    (step : stepAt b env m src = some u) (rest : Reaches b env u last)
    (good : ∀ x ∈ m.strands, ∀ g ∈ x.frames, b.code.Good g.point)
    (saved : ∀ x ∈ m.strands, ∀ (g : Frame SourcePt) gs, x.frames = g :: gs → x.mode = .run → x.pending = [] →
      b.code.siteAt g.point ≠ none → SavedRefs m.store (homeIn g.point.inside g.act) g.point.refs)
    {d : ActId} (new : Mentions u (.binding d n)) (old : ¬ Mentions m (.binding d n)) :
    ∃ x f fs, m.strand? src.concerns = some x ∧ x.frames = f :: fs ∧ f.act = d ∧
      x.mode = .run ∧ homeIn f.point.inside d n = d := by
  obtain ⟨x, f, fs, found, clear, head, rfl, v, made, p, hp, root⟩ :=
    newTarget h rows refs reach step rest new old
  have hx : x ∈ m.strands := List.mem_of_find?_eq_some found
  have valid := good x hx f (by rw [head]; exact List.mem_cons_self)
  have mode : x.mode = .run := by
    obtain ⟨_, _, _, _, _, _, run, _⟩ := made
    exact run
  refine ⟨x, f, fs, found, head, rfl, mode, ?_⟩
  cases site : b.code.siteAt f.point with
  | some s => exact siteTarget head site (saved x hx f fs head mode clear (by simp [site])) made hp root old
  | none =>
    cases role : f.point.caller with
    | none => simp [SourcePt.inside, role, homeIn]
    | some who =>
      cases who with
      | call => simp [SourcePt.inside, role, homeIn]
      | launch => simp [SiteCode.Good, role, site] at valid
      | member w =>
        simp only [SiteCode.Good, role] at valid
        simp only [SourcePt.inside, role]
        exact rowTarget h hx head site role valid.1 made hp root old

#print axioms introduced

end Kernel.DescribeProof.MemberStacks
