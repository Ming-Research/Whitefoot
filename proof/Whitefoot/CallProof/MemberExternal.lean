module

public import Whitefoot.CallProof.MemberInitial
public import Whitefoot.ConcurrencyProof.ObjectRoots
public import Whitefoot.CallProof.MemberHistory

/-! # Roots passed to a member predate the whole group [PAR-1, SHARE-2] -/

@[expose] public section


namespace Kernel.CallProof

open Lineage

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey}

theorem MemberLaunch.group (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) {v l} (mem : (v, l) ∈ (ms p).members)
    (origin : l.origin = k.origin) (site : l.site = k.site) :
    MemberLaunch c env ms p j st g members cells next v l := by
  have choice : env.overlap l.origin l.site = true := by
    rw [origin, site, L.origin, L.count]
    exact L.choice
  obtain ⟨_, _, _, _, _, _, V⟩ := member_launched_of_choice run mem (.inr choice)
  obtain ⟨rfl, rfl, rfl⟩ := launched_together run L V origin.symm site.symm
  obtain ⟨_, _, _, _, _, _, row⟩ := L.site
  obtain ⟨_, _, _, _, _, _, other⟩ := V.site
  rw [row] at other
  cases other
  exact V

/-- A state passed through a reference is held at the launch. Its
creator's origin is already reserved, just as an old binding's is. -/
theorem MemberInputs.external (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k) {d : Place}
    (passed : PassedTo c env r ms p (y, 0) t d)
    (refers : RefersTo (ms (j + 1)).store (y, 0) d.root) :
    ∀ v l, (v, l) ∈ (ms p).members → l.origin = k.origin → l.site = k.site → ¬ OwnRoot v d.root := by
  obtain ⟨x, u, hu, over⟩ := refers
  obtain ⟨start, old⟩ := R.initial_argument I.rows L hu
  intro v l mem origin site
  have V := L.group R.run mem origin site
  rcases passed.kind with ⟨b, name, root⟩ | ⟨o, root⟩
  · rw [root]
    exact V.not_old (over _ old b name root) name
  have jp := Nat.le_of_lt L.begins.lt
  have run := R.run.before jp
  have running := L.begins.begins.running
  have has := running_has running
  obtain ⟨reach, _, look, pending, _, _, frames⟩ := running
  have here := List.mem_of_find?_eq_some look
  have frame := head_framed frames
  have held := holds_passed run (Nat.le_refl j) (I.states j jp) has
    (o := o) ⟨x, u, start, root ▸ over⟩ here (ran_actor run (Nat.le_refl j) here (actor_head pending frames)) frame .self
  have counted : ∀ m, PassesThrough c env (ms j) m → HandlesCountedIn m := fun m h =>
    I.counted m ⟨h.1, reaches_append h.2 (R.run.reaches jp (Nat.le_refl _))⟩
  have good : MemberStands.Good c env (ms j) :=
    ⟨reach, counted _ ⟨reach, .refl _⟩, HeldLive.All.passed counted ⟨reach, .refl _⟩⟩
  obtain ⟨_, exists_, _⟩ := good.reached look (framed_active reach here frame) held
  have used : Reserved (ms j) o.1 :=
    (ObjectPlaces.reachedRes (ObjectPlaces.stepLaw c) reach (o := o)).2.2
      ((ObjectPlaces.life_ne _ _).mpr (by rw [exists_]; simp))
  rw [root]
  intro own
  have pre := List.isPrefixOf_iff_prefix.mp (show v.isPrefixOf o.1 = true from own)
  rw [V.id] at pre
  have := used _ _ pre
  omega

end Kernel.CallProof
