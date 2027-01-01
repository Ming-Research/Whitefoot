module

public import Whitefoot.SafetyProof.LaunchTurn
public import Whitefoot.SafetyProof.MemberBinder
public import Whitefoot.SafetyProof.MemberIteration

/-! # The physical inputs of an independent iteration [PAR-1, PAR-2] -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

private theorem savedWords {parent : Strand SourcePt} {s : Store} {events : List RowEvent}
    {lower upper : Place} {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave dest : SourcePt}
    {lo hi : Int} {refs inside owner}
    (caller : dest.caller = some (.launch (some (lo,hi)) refs inside))
    (ran : execRow parent.reach (headerReads lower upper home names next leave) s [] =
      .ok s events (.goto dest))
    (exit : leave.caller ≠ dest.caller)
    (saves : ∀ l u xs, (next l u xs).caller = some (.launch (some (l,u)) xs owner)) :
    inside = owner ∧ s.get? (parent.reached lower) = some (.owned (.int 64 false lo)) ∧
    s.get? (parent.reached upper) = some (.owned (.int 64 false hi)) ∧
    lo < hi ∧ refs.map Prod.fst = names ∧
    ∀ x v, (x,v) ∈ refs → s.get? (parent.reached (Place.binding (home x) x)) = some v := by
  rw [headerReads, execRow] at ran
  split at ran
  · rename_i _ _ a
    rw [execRow] at ran
    split at ran
    · rename_i _ _ b
      split at ran
      · rename_i l u
        split at ran
        · rename_i less
          obtain ⟨more, destEq, listed, reads⟩ := prepared ran
          rw [List.nil_append] at destEq
          rw [destEq, saves] at caller
          cases caller
          exact ⟨rfl, a, b, less, listed, reads⟩
        · simp only [execRow] at ran
          cases ran
          exact absurd rfl exit
      · cases ran
    · cases ran
  · cases ran

/-- Read the saved range at the starter's last turn before this launch.
The enclosing member selects each home before the strand redirects it. -/
private theorem lastGuard {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside)) :
    ∃ i : Fin j, ∃ parent : Strand SourcePt,
      (ms i.val).strand? st.id = some parent ∧ parent ≠ st ∧
      stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
      (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) ∧
      let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
      read n.root = some (.owned (.int 64 false lo)) ∧
      read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
      lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
      ∀ x v, (x,v) ∈ refs → read x = some v := by
  obtain ⟨i, parent, frame, fs, events, strand, frames, _, _, step, stable, own, name, pos, phase, role, ran⟩ :=
    SavedTurn.guardBefore inputs run L atSite loop
  have changed : parent ≠ st := by
    intro eq
    obtain ⟨_, top⟩ := L.site.2.2.2.1
    rw [eq, top] at frames
    have same := (List.cons.inj frames).1
    rw [← same] at role
    rcases role with plain | ⟨w, member, _⟩
    · rw [caller] at plain
      cases plain
    · rw [caller] at member
      cases member
  refine ⟨i, parent, strand, changed, step, stable, ?_⟩
  have counts : DescribeProof.RootTypes.Counts fn site.first h := siteCounts lookup
  obtain ⟨s0, _, atLoop, _⟩ := counts n counter
  have hasInfo : ∃ pi, posInfo fn site.first = some pi := by
    unfold posInfo
    rw [atLoop, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨pi, info⟩ := hasInfo
  rw [countedRoot counts counter info, ← pos, ← own]
  have info' : posInfo fn frame.point.pos = some pi := by rw [pos]; exact info
  have valid : frame.point.caller = none ∨
      ∃ w, frame.point.caller = some (.member w) ∧ code.code.hasMember w = true := by
    rcases role with plain | ⟨w, member, has, _⟩
    · exact .inl plain
    · exact .inr ⟨w, member, has⟩
  have body : code.code.base.source.fn? frame.point.fn = some fn := by rw [name]; exact found
  have isLoop : code.code.isLoop frame.point.fn frame.point.pos = true :=
    List.any_eq_true.mpr ⟨site, List.mem_of_find?_eq_some atSite, by simp [name, pos, loop]⟩
  have row := (DescribeProof.Loop.atHeader (b := code) (g := frame) valid (.inl phase) body isLoop).2
  rw [ite_eq_left phase] at row
  unfold DescribeProof.Loop.localPoint at row
  rw [ordinaryHeader fn {frame.point with caller := none} frame.act pi info'] at row
  rw [row] at ran
  rcases role with plain | ⟨w, member, _, region⟩
  · have outside : frame.point.inside = none := by simp [SourcePt.inside, plain]
    rw [outside, DescribeProof.Loop.withinFrame] at ran
    obtain ⟨rfl, result⟩ := savedWords (parent := parent) (owner := none) caller ran
      (by simp [caller]) (fun _ _ _ => rfl)
    exact result
  · have nested : frame.point.inside = some w := by simp [SourcePt.inside, member]
    rw [nested, DescribeProof.Loop.withinFrame, nestedHeader] at ran
    obtain ⟨rfl, result⟩ := savedWords (parent := parent) (owner := some w) caller ran
      (by simp [MemberAt.next, region, caller]) (by intros; simp [MemberAt.next, region])
    simpa [MemberAt.place, Place.binding, homeIn] using result

/-- Read the saved range at the starter's last turn before this launch.
The enclosing member selects each home before the strand redirects it. -/
theorem guardReads {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside)) :
    ∃ i : Fin j, ∃ parent : Strand SourcePt,
      (ms i.val).strand? st.id = some parent ∧
      stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
      (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) ∧
      let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
      read n.root = some (.owned (.int 64 false lo)) ∧
      read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
      lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
      ∀ x v, (x,v) ∈ refs → read x = some v := by
  obtain ⟨i, parent, here, _, rest⟩ := lastGuard inputs run L atSite loop found lookup counter caller
  exact ⟨i, parent, here, rest⟩

/-- Two candidate predecessors cannot differ: at the later one the earlier
candidate would already require the strand to have its launch record. -/
theorem guardReadsAt {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) :
    stepBy code env (ms i.val) st.id = some (ms (i.val+1)) ∧
    let read := fun x => (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x))
    read n.root = some (.owned (.int 64 false lo)) ∧
    read (hiddenName "upper" site.first) = some (.owned (.int 64 false hi)) ∧
    lo < hi ∧ refs.map Prod.fst = usedRefs fn [site.first] ∧
    ∀ x v, (x,v) ∈ refs → read x = some v := by
  obtain ⟨k', other, look, different, step, kept, saved⟩ :=
    lastGuard inputs run L atSite loop found lookup counter caller
  have same : k' = i := by
    apply Fin.ext
    rcases Nat.lt_trichotomy k'.val i.val with lt | eq | gt
    · exact (changed (Option.some.inj (here.symm.trans (kept i.val lt i.isLt)))).elim
    · exact eq
    · exact (different (Option.some.inj (look.symm.trans (stable k'.val gt k'.isLt)))).elim
  subst k'
  obtain rfl := Option.some.inj (look.symm.trans here)
  exact ⟨step, saved⟩

#print axioms guardReads
#print axioms guardReadsAt

end Kernel.MemberEntry
