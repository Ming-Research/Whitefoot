module

public import Whitefoot.SafetyProof.FirstReturn
public import Whitefoot.SafetyProof.MemberOperands
public import Whitefoot.SafetyProof.MemberSelection

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
  {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- A single saved name identifies the entire successful pre-read.
All other roots are whole because the starter itself was reachable. -/
theorem prepareFromOne {code : Started SiteCode}
    (run : RunTo code env ms p) (lt : j < p)
    {x v n r} (first : ReadAt code env ms j st g x v n r) :
    Preparation code env ms j st g := by
  obtain ⟨parent,frame,fs,home,names,before,after,next,earlier,lookup,step,kept,
    frames,path,exec,caller,_,_⟩ := first
  intro name value mem
  obtain ⟨a,z,whole⟩ := reachedWholeBinding (run.started (Nat.le_of_lt (Nat.lt_trans earlier lt)))
    lookup (home name) name
  exact ⟨n,.binding a z,parent,frame,fs,home,names,before,after,next,earlier,lookup,step,kept,
    frames,path,exec,caller,whole,mem⟩

/-- Evidence from the starter and its earlier turns. Only a saved
reference used at the installed node needs its ownership history. -/
structure StarterHistory (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) : Prop where
  saved : g.point.refs ≠ [] → ∃ x v n r,
    ReadAt (R.started src start received) env ms j st g x v n r
  header : ∀ s, (R.code src).siteAt g.point = some s → s.form ≠ .run →
    HeaderInput (R.started src start received) env ms j st g
  fresh : ∀ s, (R.code src).siteAt g.point = some s → s.form ≠ .run →
    ∀ fn pi, (R.source src).fn? s.fn = some fn → posInfo fn s.first = some pi →
      (loopBinder pi.stmt s.first).startsWith copyPrefix = false ∧
      loopBinder pi.stmt s.first ∉
        ((loopMember s.fn fn g.point.inside g.act s.first pi (g.point.refs.map (·.1))).inputs ++
          g.point.refs).map Prod.fst
  trail : ∀ x v prior rest, g.point.refs = prior ++ (x,v)::rest → x ∉ rest.map Prod.fst →
    ∀ c a place, Uses w src (es[k.index]'L.index).1 c a place x → ∀ ts, v.targets = some ts →
    ∃ root i, (ms j).store.rootExists root = true ∧
      ∀ h, a.holders.find? (·.name == x) = some h →
      ∀ n r, ReadAt (R.started src start received) env ms j st g x v n r → ∃ bound,
        Copies (R.started src start received) env ms root x v ts i bound n r ∧
        Trail w src (R.started src start received) env ms j root ts v i bound h (ms j).trace a

theorem StarterHistory.inputs {w : Witness R}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (h : StarterHistory w src start received L) (run : RunTo (R.started src start received) env ms p) :
    LaunchInputs w src start received run L := by
  have prep : Preparation (R.started src start received) env ms j st g :=
    by
      intro x v mem
      obtain ⟨_,_,_,_,one⟩ := h.saved (by intro e; rw [e] at mem; cases mem)
      exact prepareFromOne run L.begins.lt one x v mem
  refine ⟨prep, ?_, ?_⟩
  · intro site here loop
    obtain ⟨s, atSite, ⟨fn, found, made⟩, _⟩ := sourceLaunchRow L
    have eq := Option.some.inj (atSite.symm.trans here)
    subst site
    have pos : ∃ pi, posInfo fn s.first = some pi := by
      cases form : s.form with
      | run => exact (loop form).elim
      | loop | certified =>
        rw [form] at made
        obtain ⟨pi, info, _⟩ := made
        exact ⟨pi, info⟩
    obtain ⟨pi, info⟩ := pos
    exact ⟨h.header s here loop, fn, pi, found, info, h.fresh s here loop fn pi found info⟩
  intro x v prior rest saved last c a place use
  obtain ⟨_, _, _, _, _, targets⟩ := prep.lookup (x := x) (v := v) (by rw [saved]; simp)
  obtain ⟨ts, eq⟩ := Option.isSome_iff_exists.mp targets
  obtain ⟨root, i, live, history⟩ := h.trail x v prior rest saved last c a place use ts eq
  exact ⟨root, i, ts, use.2.1, use.2.2, live, eq, history⟩

theorem directHistory (w : Witness R)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {s : SourceSite} (here : (R.code src).siteAt g.point = some s)
    (form : s.form = .run) (empty : g.point.refs = []) :
    StarterHistory w src start received L := by
  have only : ∀ t, (R.code src).siteAt g.point = some t → t.form ≠ .run → False := by
    intro t found ne
    cases Option.some.inj (here.symm.trans found)
    exact ne form
  refine ⟨fun ne => (ne empty).elim, fun t h l => (only t h l).elim,
    fun t h l => (only t h l).elim, ?_⟩
  intro x v prior rest saved
  simp [empty] at saved

#print axioms StarterHistory.inputs
end Kernel.MemberEntry
