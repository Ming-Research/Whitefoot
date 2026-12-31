module

public import Whitefoot.ConcurrencyProof.RunningFrames
public import Whitefoot.ConcurrencyProof.FrameSample
public import Whitefoot.SafetyMachine

/-!
# Where a member's first frame stands

An overlap site begins each member in the member's own first activation
[PAR-1, WAIT-2]. Where every member's entry satisfies `G`, and the row at a
point of `G` makes no self-tail transfer and goes on at points of `G`, the
frame of that activation stands at a point of `G` as long as it lasts
(`firstFrames`). So the frame never makes the transfer that would end the
member's activation.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- Frame `f` runs in the first activation of one of the members `ms`. -/
def FirstOf (ms : List (StrandId × MemberKey)) (f : Frame P) : Prop := f.act.2 = 0 ∧ ∃ k, (f.act.1, k) ∈ ms

/-- A control a member's first frame may end a row in: one that leaves the
frame at a point of `G`, or ends the member or the execution. A self-tail
transfer is none. -/
def Control.StaysFirst (G : P → Prop) : Control P → Prop
  | .goto n | .call _ _ _ n | .start _ _ _ n _ | .join n | .joinOne _ n | .overlap _ _ n | .create _ _ _ _ n
  | .share _ _ n | .close _ _ n | .scopeExit _ _ n | .atomicBegin _ _ n | .atomicEnd n | .host _ _ _ _ _ n
  | .input _ n => G n
  | .ret _ | .endExecution .. => True
  | .tail _ _ _ => False

/-- The point a waiting strand goes on at satisfies `G`. -/
def Mode.Onward (G : P → Prop) : Mode P → Prop
  | .run => True
  | .joining _ _ n | .host _ _ _ n _ | .atomic _ _ _ n => G n

/-- A control that begins members only at points of `G`. -/
def Control.BeginsAt (G : P → Prop) : Control P → Prop
  | .overlap members _ _ => ∀ e ∈ members, G e.1
  | _ => True

structure RowsKeepFirst [Code C P] (c : C) (G : P → Prop) : Prop where
  begins : ∀ pt act, RowFinishes (Control.BeginsAt G) (Code.rowAt c pt act)
  stays : ∀ pt act, G pt → RowFinishes (Control.StaysFirst G) (Code.rowAt c pt act)

/-- Each first frame of a member stands at a point of `G`, and one that runs a
strand that waits goes on at one. -/
structure Strand.FirstAt (G : P → Prop) (ms : List (StrandId × MemberKey)) (st : Strand P) : Prop where
  frames : ∀ f ∈ st.frames, FirstOf ms f → G f.point
  mode : ∀ f callers, st.frames = f :: callers → FirstOf ms f → st.mode.Onward G

/-- The host's production of an outcome writes the values it gives through the
call's arguments, and marks what it records as its own. -/
theorem produce_writes {m n : Machine P} {s : StrandId} {hs : List ObjId} {k : Nat} {v : Held}
    {ws : List (Place × Held)} (h : produce m s hs k v ws = .ok n) :
    ∃ u, writePairs (m.emit s [.hostProduce k v (ws.map Prod.snd)]) s hs ws = .ok u ∧
      n = u.markHost m.trace.size := by
  simp only [produce] at h
  cases wrote : writePairs (m.emit s [.hostProduce k v (ws.map Prod.snd)]) s hs ws with
  | error _ =>
    rw [wrote] at h
    cases h
  | ok u =>
    rw [wrote] at h
    cases h
    exact ⟨u, rfl, rfl⟩

namespace FirstFrames

open FrameStep StepWalk ReadyArrivalsProof EndOf

variable {G : P → Prop} {m n : Machine P} {ms : List (StrandId × MemberKey)}

/-! ## The strands of a machine -/

def All (K : Strand P → Prop) (m : Machine P) : Prop := ∀ st ∈ m.strands, K st

variable {K : Strand P → Prop}

private theorem keep (h : All K m) (same : n.strands = m.strands) : All K n := by
  intro st hst
  rw [same] at hst
  exact h st hst

private theorem set (h : All K m) {y : Strand P} (hy : K y) : All K (m.setStrand y) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  split
  · exact hy
  · exact h z hz

private theorem append (h : All K m) {y : Strand P} (same : n.strands = m.strands ++ [y]) (hy : K y) : All K n := by
  intro x hx
  rw [same] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · obtain rfl := List.mem_singleton.mp hx
    exact hy

private theorem cons {Q : Frame P → Prop} {f : Frame P} {fs : List (Frame P)} (hf : Q f) (hfs : ∀ g ∈ fs, Q g) :
    ∀ g ∈ f :: fs, Q g :=
  List.forall_mem_cons.mpr ⟨hf, hfs⟩

/-! ## The members a site begins -/

/-- What beginning members of origin `o` from `m` leaves: each member it adds
is numbered by a count of `o` from `m`'s up to `n`'s. -/
structure Adds (o : StrandId) (m n : Machine P) : Prop where
  grow : (m.counts o).started ≤ (n.counts o).started
  members : ∀ x ∈ n.members, x ∈ m.members ∨
    ∃ j, (m.counts o).started ≤ j ∧ j < (n.counts o).started ∧ x.1 = o ++ [j]

theorem Adds.next {o : StrandId} {u v w : Machine P} {k : MemberKey}
    (count : (v.counts o).started = (u.counts o).started + 1)
    (one : v.members = u.members ++ [(o ++ [(u.counts o).started], k)]) (h : Adds o v w) : Adds o u w := by
  have grow := h.grow
  refine ⟨by omega, fun x hx => ?_⟩
  rcases h.members x hx with old | ⟨j, low, up, eq⟩
  · rw [one] at old
    rcases List.mem_append.mp old with old | new
    · exact .inl old
    · obtain rfl := List.mem_singleton.mp new
      exact .inr ⟨_, Nat.le_refl _, by omega, rfl⟩
  · exact .inr ⟨j, by omega, up, eq⟩

private theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), All K m →
      (∀ e ∈ entries, ∀ y : Strand P, y.mode = .run → (∀ f ∈ y.frames, f.point = e.1) → K y) →
      All K (startMembers m s o site cells r i entries).1 ∧ Adds o m (startMembers m s o site cells r i entries).1
  | [], _, _, h, _ => ⟨h, Nat.le_refl _, fun _ hx => .inl hx⟩
  | (entry, args) :: rest, i, m, h, good => by
    rw [startMembers_cons]
    have here : All K (startNext m s o site cells r i entry args) := by
      unfold startNext
      refine keep ?_ (Machine.emit_strands _ _ _)
      refine append h rfl (good _ List.mem_cons_self _ rfl fun f hf => ?_)
      obtain rfl := List.mem_singleton.mp hf
      rfl
    obtain ⟨all, adds⟩ := launch s o site cells r rest (i + 1) _ here fun e he => good e (List.mem_cons_of_mem _ he)
    refine ⟨all, adds.next (k := { origin := o, site, index := i, taken := true }) ?_ ?_⟩
    · exact (congrArg Counts.started ((counts_emit _ _ _ _).trans (Lineage.countsSet _ _ _ _))).trans (by simp)
    · unfold startNext
      rw [FrameSample.emit_members]
      rfl

private theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), (∀ e ∈ entries, G e.1) →
      (inOrderMembers m o site i entries).1.strands = m.strands ∧
        (∀ g ∈ (inOrderMembers m o site i entries).2, G g.point) ∧ Adds o m (inOrderMembers m o site i entries).1
  | [], _, _, _ => ⟨rfl, fun _ mem => (by cases mem), Nat.le_refl _, fun _ hx => .inl hx⟩
  | (entry, args) :: rest, i, m, good => by
    rw [inOrderMembers_cons]
    obtain ⟨strands, frames, adds⟩ := inOrder o site rest (i + 1) (inOrderNext m o site i args)
      fun e he => good e (List.mem_cons_of_mem _ he)
    refine ⟨strands.trans rfl, cons (Q := fun g => G g.point) (good _ List.mem_cons_self) frames,
      adds.next (k := { origin := o, site, index := i, taken := false }) ?_ rfl⟩
    exact (congrArg Counts.started (Lineage.countsSet _ _ _ _)).trans (by simp)

/-! ## The invariant through a step -/

/-- Every strand's first frames stand where they may, and each member is
numbered by its origin's count of what it started. -/
structure Good (G : P → Prop) (m : Machine P) : Prop where
  strands : All (Strand.FirstAt G m.members) m
  numbered : ∀ x ∈ m.members, ∀ o i, x.1 = o ++ [i] → i < (m.counts o).started

private theorem runs {md : Mode P} (run : md = .run) {K : Frame P → List (Frame P) → Prop} :
    ∀ f callers, K f callers → FirstOf ms f → md.Onward G := by
  intro _ _ _ _
  rw [run]
  exact True.intro

private theorem onward {md md' : Mode P} (eq : md = md') (on : md.Onward G) : md'.Onward G := eq ▸ on

private theorem goto {st y : Strand P} {next : P} (h : st.FirstAt G ms) (on : st.mode.Onward G → G next)
    (same : y.frames = st.frames) (run : y.mode = .run) : (y.goto next).FirstAt G ms := by
  unfold Strand.goto
  split
  · rename_i f rest eq
    rw [same] at eq
    refine ⟨cons (Q := fun g => FirstOf ms g → G g.point) (fun first => on (h.mode f rest eq first)) ?_,
      runs run⟩
    intro g hg
    exact h.frames g (by rw [eq]; exact List.mem_cons_of_mem _ hg)
  · exact ⟨fun f hf => h.frames f (same ▸ hf), runs run⟩

private theorem alike {st y : Strand P} (h : st.FirstAt G ms) (same : y.frames = st.frames) (mode : y.mode = st.mode) :
    y.FirstAt G ms :=
  ⟨fun f hf => h.frames f (same ▸ hf), fun f callers eq first => onward mode.symm (h.mode f callers (same ▸ eq) first)⟩

/-- A control that launches no site. -/
private theorem control {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} (h : applyControl env m st f callers ctl accs eff = .next n e)
    (site : ¬∃ members cells next, ctl = .overlap members cells next) (hm : All (Strand.FirstAt G ms) m)
    (hst : st.FirstAt G ms) (run : st.mode = .run) (frames : st.frames = f :: callers)
    (fresh : ¬∃ k, (f.origin ++ [(m.counts f.origin).started], k) ∈ ms) (acts : 0 < (m.counts f.origin).acts)
    (hk : FirstOf ms f → ctl.StaysFirst G) : All (Strand.FirstAt G ms) n := by
  have below : ∀ g ∈ callers, FirstOf ms g → G g.point := fun g hg =>
    hst.frames g (by rw [frames]; exact List.mem_cons_of_mem _ hg)
  have moved : ∀ g : Frame P, g.act = f.act → (FirstOf ms f → G g.point) →
      ∀ x ∈ g :: callers, FirstOf ms x → G x.point := fun g act there =>
    cons (Q := fun g => FirstOf ms g → G g.point) (fun first => there (by unfold FirstOf at first ⊢; rwa [← act])) below
  have none : ∀ g ∈ ([] : List (Frame P)), FirstOf ms g → G g.point := fun _ mem => by cases mem
  have later : ∀ g : Frame P, g.act.2 = (m.counts f.origin).acts → FirstOf ms g → G g.point := fun g eq first => by
    have zero := first.1
    omega
  have stay : FirstOf ms f → G f.point := hst.frames f (by rw [frames]; exact List.mem_cons_self)
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm ⟨moved _ rfl hk, runs run⟩
  | call entry args dests resume =>
    simp only [applyControl] at h
    cases h
    refine set (keep hm ?_) ⟨cons (Q := fun g => FirstOf ms g → G g.point) (later _ rfl) (moved _ rfl hk),
      runs run⟩
    exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _)
  | ret results =>
    cases callers <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact keep hm (Machine.emit_strands _ _ _))
      | (cases h
         exact set (keep hm (lifecycleWrite_strands (by assumption))) ⟨none, runs run⟩)
      | (cases h
         exact set (keep hm ((writePairs_strands (by assumption)).trans
           (show ((m.emit st.id (activationEnd m f.act)).dropActivation f.act).strands = m.strands from
             Machine.emit_strands _ _ _))) ⟨below, runs run⟩)
      | (cases h
         exact set (keep hm (Machine.lastReturn_strands _ _ _)) ⟨none, runs run⟩)
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (keep hm ?_) ⟨cons (Q := fun g => FirstOf ms g → G g.point) (later _ rfl) below,
           runs run⟩
         exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _))
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    refine set ?_ ⟨moved _ rfl hk, runs run⟩
    refine append (y := { id := f.origin ++ [(m.counts f.origin).started],
                          frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0),
                                       origin := f.origin ++ [(m.counts f.origin).started] }],
                          resultTo := dest, resultRelease := walk }) hm ?_
      ⟨cons (Q := fun g => FirstOf ms g → G g.point) (fun first => absurd first.2 fresh) none, runs rfl⟩
    exact Machine.emit_strands _ _ _
  | join next =>
    simp only [applyControl] at h
    cases h
    refine set hm ⟨moved _ rfl stay, fun g rest eq first => ?_⟩
    cases eq
    exact hk first
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set hm ⟨moved _ rfl stay, fun g rest eq first => ?_⟩
      cases eq
      exact hk first
    · cases h
  | overlap members cells next => exact absurd ⟨_, _, _, rfl⟩ site
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm ((OwnStep.setCounts_strands _ _ _).trans (create_strands (by assumption))))
        ⟨moved _ rfl hk, runs run⟩
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.share_strands (by assumption)))
        ⟨moved _ rfl hk, runs run⟩
    · cases h
  | close handle dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.close_strands (by assumption)))
        ⟨moved _ rfl hk, runs run⟩
    · cases h
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set (keep hm ?_) ⟨moved _ rfl hk, runs run⟩
      split
      · rfl
      · exact Machine.emit_strands _ _ _
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (keep hm (OwnStep.begins_strands (by assumption))) ⟨hst.frames, fun g rest eq first => ?_⟩
         have eq : st.frames = g :: rest := eq
         rw [frames] at eq
         cases eq
         exact hk first)
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.complete_strands _ (by assumption)))
        ⟨moved _ rfl hk, runs run⟩
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine set (keep hm ?_) ⟨moved _ rfl hk, fun g rest eq first => ?_⟩
        · exact (Machine.emit_strands _ _ _).trans rfl
        cases eq
        exact hk first
    · split at h
      · cases h
      · rename_i wrote
        split at h
        · rename_i stored
          cases h
          exact set (keep hm ((lifecycleWrite_strands stored).trans ((writePairs_strands wrote).trans
            ((Machine.emit_strands _ _ _).trans rfl))))
            ⟨moved _ rfl hk, runs run⟩
        · cases h
  | input dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm ((OwnStep.setCounts_strands _ _ _).trans (lifecycleWrite_strands (by assumption))))
        ⟨moved _ rfl hk, runs run⟩
    · cases h
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact keep hm ((OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans rfl))

/-- The launch of a site. -/
private theorem site {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P} {accs : List Access}
    {eff e : List Effect}
    (h : applyControl env m st f callers (.overlap members cells next) accs eff = .next n e) (hm : Good G m)
    (hst : st.FirstAt G m.members) (run : st.mode = .run) (frames : st.frames = f :: callers)
    (used : ∀ y ∈ m.strands, ∀ g ∈ y.frames, ∀ i, g.act.1 = f.origin ++ [i] → i < (m.counts f.origin).started)
    (own : ∀ g ∈ st.frames, ∀ i, g.act.1 = f.origin ++ [i] → i < (m.counts f.origin).started)
    (grow : ∀ o, (m.counts o).started ≤ (n.counts o).started) (entries : ∀ e ∈ members, G e.1)
    (hk : FirstOf m.members f → G next) : Good G n := by
  -- An activation that was there is no new member's.
  have old : ∀ {ms' : List (StrandId × MemberKey)} {b : Nat} {g : Frame P},
      (∀ x ∈ ms', x ∈ m.members ∨ ∃ j, (m.counts f.origin).started ≤ j ∧ j < b ∧ x.1 = f.origin ++ [j]) →
      (∀ i, g.act.1 = f.origin ++ [i] → i < (m.counts f.origin).started) → FirstOf ms' g → FirstOf m.members g := by
    rintro ms' b g new there ⟨zero, k, mem⟩
    rcases new _ mem with was | ⟨j, low, _, eq⟩
    · exact ⟨zero, k, was⟩
    · have := there j eq
      omega
  have raise : ∀ {ms' : List (StrandId × MemberKey)} {b : Nat} {y : Strand P},
      (∀ x ∈ ms', x ∈ m.members ∨ ∃ j, (m.counts f.origin).started ≤ j ∧ j < b ∧ x.1 = f.origin ++ [j]) →
      (∀ g ∈ y.frames, ∀ i, g.act.1 = f.origin ++ [i] → i < (m.counts f.origin).started) →
      y.FirstAt G m.members → y.FirstAt G ms' := by
    intro ms' b y new there first
    refine ⟨fun g hg one => first.frames g hg (old new (there g hg) one), fun g rest eq one => ?_⟩
    exact first.mode g rest eq (old new (there g (by rw [eq]; exact List.mem_cons_self)) one)
  have number : ∀ {v : Machine P},
      Adds f.origin (m.setCounts f.origin
        { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) v →
      (∀ x ∈ v.members, x ∈ m.members ∨
        ∃ j, (m.counts f.origin).started ≤ j ∧ j < (v.counts f.origin).started ∧ x.1 = f.origin ++ [j]) := by
    intro v adds x hx
    have there := adds.members x hx
    rw [Lineage.countsSet, ite_eq_left rfl] at there
    exact there
  have finish : ∀ (v w : Machine P) (z : Strand P),
      Adds f.origin (m.setCounts f.origin
        { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) v →
      All (Strand.FirstAt G v.members) v → w.strands = v.strands → w.members = v.members →
      (∀ o, w.counts o = v.counts o) → (∀ o, (m.counts o).started ≤ (v.counts o).started) →
      z.FirstAt G v.members → Good G (w.setStrand z) := by
    intro v w z adds all strands same counts more hz
    have same' : (w.setStrand z).members = v.members := same
    refine ⟨by rw [same']; exact set (keep all strands) hz, fun x hx o i eq => ?_⟩
    rw [same'] at hx
    show i < (w.counts o).started
    rw [counts]
    rcases number adds x hx with was | ⟨j, _, up, made⟩
    · exact Nat.lt_of_lt_of_le (hm.numbered x was o i eq) (more o)
    · obtain ⟨rfl, rfl⟩ := Lineage.sameEdge (eq.symm.trans made)
      exact up
  simp only [applyControl] at h
  split at h
  · cases h
    have adds := (launch (K := fun _ : Strand P => True) st.id f.origin (m.counts f.origin).sites cells st.reach
      members 0 (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
      (fun _ _ => True.intro) (fun _ _ _ _ _ => True.intro)).2
    have new := number adds
    have all := (launch (K := Strand.FirstAt G _) st.id f.origin (m.counts f.origin).sites cells st.reach
      members 0 (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
      (fun y hy => raise new (used y hy) (hm.strands y hy))
      (fun e he y mode points => ⟨fun g hg _ => by rw [points g hg]; exact entries e he,
        runs mode⟩)).1
    refine finish _ _ _ adds all rfl rfl (fun _ => rfl) grow
      ⟨(raise new own hst).frames, fun g rest eq one => ?_⟩
    have eq : st.frames = g :: rest := eq
    have there := own g (by rw [eq]; exact List.mem_cons_self)
    rw [frames] at eq
    cases eq
    exact hk (old new there one)
  · cases h
    obtain ⟨strands, points, adds⟩ := inOrder f.origin (m.counts f.origin).sites members 0
      (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) entries
    have new := number adds
    have all := keep (m := m) (K := Strand.FirstAt G _) (fun y hy => raise new (used y hy) (hm.strands y hy)) (strands.trans rfl)
    refine finish _ _ _ adds all (Machine.emit_strands _ _ _) (FrameSample.emit_members _ _ _)
      (fun o => counts_emit _ _ _ o)
      (fun o => Nat.le_trans (grow o) (Nat.le_of_eq (congrArg Counts.started (counts_emit _ _ _ o))))
      ⟨fun g hg one => ?_, runs run⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact points g hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact hk (old new (own f (by rw [frames]; exact List.mem_cons_self)) one)
      · exact (raise new own hst).frames g (by rw [frames]; exact List.mem_cons_of_mem _ hg) one

private theorem owed {st : Strand P} {p : Pending} {e : List Effect} (h : pendingStep m st p = .next n e)
    (hm : All K m) (hst : ∀ y : Strand P, y.frames = st.frames → y.mode = st.mode → K y) : All K n := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · cases h
      exact set (keep hm (release_strands (by assumption))) (hst _ rfl rfl)
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · cases h
      exact set (keep hm (endOfLife_strands (by assumption))) (hst _ rfl rfl)
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact set (keep hm (Machine.emit_strands _ _ _)) (hst _ rfl rfl)

variable [Code C P] {c : C} {env : Env}

private theorem own (rows : RowsKeepFirst c G) (reach : Reaches c env (Machine.start c) m) {s : StrandId}
    {e : List Effect} (h : stepStrand c env m s = .next n e) (hm : Good G m)
    (grow : ∀ o, (m.counts o).started ≤ (n.counts o).started) : Good G n := by
  have same : n.members = m.members → All (Strand.FirstAt G m.members) n → Good G n := fun same all =>
    ⟨by rw [same]; exact all, fun x hx o i eq =>
      Nat.lt_of_lt_of_le (hm.numbered x (same ▸ hx) o i eq) (grow o)⟩
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have there : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hst : st.FirstAt G m.members := hm.strands st there
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact same (Machine.members_of_kept (pendingStep_kept h)) (owed h hm.strands fun y fr md => alike hst fr md)
  · split at h
    · rename_i run
      have run : st.mode = .run := run
      simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers eq
        have eq : st.frames = f :: callers := eq
        split at h
        · cases h
        · rename_i store evs ctl row
          obtain ⟨stamp, windows, h⟩ := Machine.stamped h
          have strands := ReplaySteps.stamped_strands m st.id store evs stamp
          have members : (m.afterStampedRow st.id store evs stamp).members = m.members := by
            rw [Machine.afterStampedRow_eq]
            exact Machine.members_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _))
          have counts := ReplaySteps.stamped_counts m st.id store evs stamp
          have stays : FirstOf m.members f → ctl.StaysFirst G := fun first =>
            own_execRow_finishes _ (rows.stays _ _ (hst.frames f (by rw [eq]; exact List.mem_cons_self) first)) row
          have numbered : ∀ y ∈ m.strands, ∀ g ∈ y.frames, ∀ i, g.act.1 = f.origin ++ [i] →
              i < (m.counts f.origin).started := by
            intro y hy g hg i eq
            have home := StrandOrigins.homes reach y.id y (strand?_of_nodup (strandIds_nodup reach) hy) g hg
            exact (inv_reaches reach (inv_start c)).frames y hy g hg _ _ (by rw [← home, eq]; exact List.prefix_refl _)
          by_cases launches : ∃ members cells next, ctl = .overlap members cells next
          · obtain ⟨entries, cells, next, rfl⟩ := launches
            have began := own_execRow_finishes _ (rows.begins f.point f.act) row
            refine site h ⟨by rw [members]; exact keep hm.strands strands, fun x hx o i eq => ?_⟩
              (by rw [members]; exact alike hst rfl rfl) run eq ?_ ?_ (fun o => by rw [counts]; exact grow o) began
              (by rw [members]; exact fun first => stays first)
            · rw [members] at hx
              rw [counts]
              exact hm.numbered x hx o i eq
            · rw [strands, counts]
              exact numbered
            · rw [counts]
              exact numbered st there
          · refine same ((congrArg (·.2.1) (applyControl_sites h launches)).trans members)
              (control h launches (keep hm.strands strands) (alike hst rfl rfl) run eq ?_ ?_ stays)
            · rintro ⟨k, mem⟩
              rw [counts] at mem
              exact Nat.lt_irrefl _ (hm.numbered _ mem _ _ rfl)
            · rw [counts]
              exact (inv_reaches reach (inv_start c)).first _
    · rename_i ids cells next eq
      split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i joined
            cases h
            refine same (Machine.members_of_kept ?_) (set (keep hm.strands ?_)
              (goto hst (fun on => by have := onward (G := G) eq on; exact this) rfl rfl))
            · rw [setStrand_kept, dropActivations_kept, emit_kept, joinResults_kept joined, reduceCells_kept reduced,
                emit_kept]
            · exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ joined).trans
                ((OwnStep.reduceCells_strands _ reduced).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    · rename_i k dest writes next made eq
      split at h
      · cases h
      · split at h
        · rename_i written
          cases h
          refine same (Machine.members_of_kept ?_) (set (keep hm.strands ?_)
            (goto hst (fun on => by have := onward (G := G) eq on; exact this) rfl rfl))
          · rw [setStrand_kept, lifecycleWrite_kept written, emit_kept]
          · exact (lifecycleWrite_strands written).trans (Machine.emit_strands _ _ _)
        · cases h
    · rename_i o hd seen next eq
      have on : st.mode.Onward G → G next := fun on => by
        have := onward (G := G) eq on
        exact this
      refine same (Machine.members_of_kept (atomicStep_kept h)) ?_
      simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (keep hm.strands (Machine.emit_strands _ _ _)) (goto hst on rfl rfl))
        | (cases h
           exact set (keep hm.strands (Machine.emit_strands _ _ _)) ⟨hst.frames, fun f callers there first => on (hst.mode f callers there first)⟩)
        | (cases h
           exact set hm.strands ⟨hst.frames, fun f callers there first => on (hst.mode f callers there first)⟩)

omit [Code C P] in
private theorem produced {s : StrandId} (h : produceStep env m s = some n)
    (hm : All (Strand.FirstAt G ms) m) : All (Strand.FirstAt G ms) n := by
  unfold produceStep at h
  split at h
  · cases h
  · rename_i st hs
    have hst := hm st (List.mem_of_find?_eq_some hs)
    split at h
    · rename_i k dest writes next eq
      split at h
      · dsimp only at h
        split at h
        · rename_i made
          cases h
          obtain ⟨u, wrote, rfl⟩ := produce_writes made
          refine keep (m := (u.markHost m.trace.size).setStrand
            { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) })
            (set (keep hm ?_) ?_) rfl
          · exact (writePairs_strands wrote).trans (Machine.emit_strands _ _ _)
          · exact ⟨hst.frames, fun f callers there first => by
              have := onward (G := G) eq (hst.mode f callers there first)
              exact this⟩
        · cases h
      · cases h
    · cases h

private theorem good (rows : RowsKeepFirst c G) (reach : Reaches c env (Machine.start c) m) : Good G m := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c) (Good G) ?_ ?_ reach
  · exact ⟨fun st _ => ⟨fun f _ first => absurd first.2 fun ⟨_, mem⟩ => List.not_mem_nil mem,
      fun f _ _ first => absurd first.2 fun ⟨_, mem⟩ => List.not_mem_nil mem⟩,
      fun x hx => absurd hx List.not_mem_nil⟩
  intro m n src here hm step
  have grow : ∀ o, (m.counts o).started ≤ (n.counts o).started := fun o =>
    ((stepAt_rel (inv_reaches here (inv_start c)) step).grow o).2
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step
         exact ⟨fun st hst => hm.strands st hst, fun x hx o i eq => hm.numbered x hx o i eq⟩)
  | host s =>
    simp only [stepAt] at step
    split at step
    · have same := Machine.members_of_kept (produce_kept step)
      exact ⟨by rw [same]; exact produced step hm.strands, fun x hx o i eq =>
        Nat.lt_of_lt_of_le (hm.numbered x (same ▸ hx) o i eq) (grow o)⟩
    · cases step
  | strand s =>
    have step : stepBy c env m s = some n := step
    obtain ⟨n', e, next⟩ := stepBy_next step
    simp only [stepBy, next] at step
    split at step
    · cases step
      have after := own rows here next hm fun o => grow o
      exact ⟨fun st hst => after.strands st hst, fun x hx o i eq => after.numbered x hx o i eq⟩
    · cases step

end FirstFrames

/-- At a reached machine every member's first frame stands at a point of `G`,
and goes on at one when its strand has waited. -/
theorem firstFrames [Code C P] {c : C} {env : Env} {G : P → Prop} {m : Machine P} (rows : RowsKeepFirst c G)
    (reach : Reaches c env (Machine.start c) m) : ∀ st ∈ m.strands, st.FirstAt G m.members :=
  (FirstFrames.good rows reach).strands

end Kernel
