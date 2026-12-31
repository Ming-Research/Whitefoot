module

public import Whitefoot.CallProof.HandBackHomes
public import Whitefoot.CallProof.MemberSupplied
public import Whitefoot.CallProof.MemberExternal
public import Whitefoot.CallProof.MemberListed

/-! The exiting member names the binding. Each intervening member
supplies a write in its own view, at its own launch index. -/

@[expose] public section


namespace Kernel.CallProof

variable {T Q : Type} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {ms : Nat → Machine SourcePt} {p j t n : Nat} {s y : StrandId}
  {st : Strand SourcePt} {g : Frame SourcePt} {members : Launch.Entries SourcePt}
  {cells : List Cell} {next : SourcePt} {k : MemberKey} {x : ActId} {a : Access}

/-- The owner is older than the launch of every member below it.
The physical root therefore belongs to none of the siblings. -/
theorem PassedHandBack.receiverAt {d : ActId} {name : String}
    (back : PassedHandBack c r env ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (below : BegunFrom c env ms p (y, 0) x)
    (place : a.place = Place.binding d name) (outside : ¬ BegunFrom c env ms p (y, 0) d) :
    FrameStep.Allocated (ms j) d ∧ j < t ∧ HandBackPath c env ms t d g.act ∧
    ∀ v l, (v, l) ∈ (ms p).members → l.origin = k.origin → l.site = k.site →
      ¬ OwnRoot v a.place.root := by
  obtain ⟨_, _, _, owner, _, _, _, _, _, _, key, _, _, path, _, dest⟩ := back
  have target := (Root.binding.inj (congrArg Place.root (place.symm.trans dest))).1
  subst d
  obtain ⟨old, earlier, prior, _⟩ := path.atLaunch run lt below outside L.begins.begins L.begins.lt
  refine ⟨old, earlier, prior, ?_⟩
  intro v l mem origin site
  rw [dest]
  exact (L.group run mem origin site).not_old old key

/-- A regular function entry cannot carry a passed handback across
its boundary. The same beginning would have had to launch members. -/
theorem PassedHandBack.excludesCall {A : ActId} {z : StrandId}
    (back : PassedHandBack c r env ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p)
    (begins : BeginsAt c env (ms j) z st g (ms (j+1)) A) (jp : j < p)
    (below : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place)
    {store events entry args dests cont}
    (called : execRow st.reach (Code.rowAt c g.point g.act) (ms j).store [] =
      .ok store events (.call entry args dests cont)) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, path, _, dest⟩ := back
  have outside := (path.receiver run lt below passed dest).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, row⟩ := path.atLaunch run lt below outside begins jp
  rw [called] at row
  cases row

variable [DecidableEq T] {view : LaunchReading SourcePt Q T}

/-- Keep the unresolved case attached to an actual write entry.
For a resolved entry use the selected place after the view's renaming. -/
theorem ReceiverListing.ofSelection {ty : SourceTyping}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms p) (lt : t < p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (below : BegunFrom c env ms p (y, 0) x)
    (ends : ∀ s st fr name, RunningFrame c env (ms t) s st fr →
      r.memberEnd fr.point = some name → c.code.memberEnd fr.point = some name)
    (selection : PassedHandBack c r env ms t n s x a →
      ∀ z fr (w : MemberAt) f outside name,
      RunningFrame c env (ms t) s z fr → fr.act = x →
      fr.point.caller = some (.member w) → fr.point.phase = memberReturnPhase →
      c.code.hasMember w = true →
      c.code.base.source.fn? w.fn = some f → w.bound = boundRefs f w.region outside →
      name ∈ w.bound → a.place = Place.binding (w.owner x name) name →
      FrameStep.Allocated (ms j) (w.owner x name) → HandBackPath c env ms t (w.owner x name) g.act →
      ∃ u : FootAccess Q, u.use.writes = true ∧
        ((u ∈ ((view.views g.point).member k.index).accesses ∧ u.own = false ∧ u.place = none) ∨
          ∃ q loc v sel, ListedSelection view (ms j) g k.index u q loc v sel ∧
            ∃ z ∈ sel.reach, view.place g.point g.act z = Place.binding (w.owner x name) name)) :
    ReceiverListing c env r view ms p j t n g y k.index s x a := by
  intro back d name place outside
  obtain ⟨old, _, prior, _⟩ := back.receiverAt run lt L below place outside
  obtain ⟨z, fr, w, f, names, active, act, role, phase, placed, fn, bound, mem, owner⟩ :=
    HandBackHomes.receiver inputs (run.before (Nat.le_of_lt lt))
      (fun _ _ _ _ _ _ _ _ _ _ _ h => HandBackHomes.identifyEnd ends h) back place
  refine ⟨z, fr, w, f, names, active, act, role, phase, placed, fn, bound, mem, owner, ?_⟩
  rw [← owner] at place old prior
  obtain ⟨u, writes, ⟨listed, external, unresolved⟩ | ⟨q, loc, v, sel, listed, dest, hit, eq⟩⟩ :=
    selection back z fr w f names name active act role phase placed fn bound mem place old prior
  · exact ⟨u, listed, external, writes, .inl unresolved⟩
  · exact ⟨u, listed.mem, listed.external, writes,
      .inr ⟨q, _, listed.resolved, listed.place hit, by rw [eq]; exact ov_covers_refl _⟩⟩

#print axioms PassedHandBack.receiverAt
#print axioms PassedHandBack.excludesCall
#print axioms ReceiverListing.ofSelection

end Kernel.CallProof
