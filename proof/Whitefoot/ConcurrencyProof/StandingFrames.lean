module

public import Whitefoot.ReferenceLedger
public import Whitefoot.ConcurrencyProof.JoinsOwed
public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.ConcurrencyProof.FrameSample
public import Whitefoot.SafetyMachine

/-!
# What a row leaves of what every frame's point satisfies

A step runs the row of one frame, or none. Where a relation between an
activation and the point its frame stands at, or goes on at when its strand
has waited, holds of every frame before the step, and the row of the frame
that runs leads that activation and those it begins to points of a second
relation, which every other activation keeps, the second relation holds of
every frame after it (`StandingFrames.step`). The relations may read what an
execution has done, as `referencesFollowed` does.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- A control that goes on in its own activation at a point `now`, and begins
others at points `fresh`, or `member` where the activation is an overlap
site's member. -/
def Control.LeadsTo (now fresh member : P → Prop) : Control P → Prop
  | .goto n | .join n | .joinOne _ n | .create _ _ _ _ n | .share _ _ n | .close _ _ n | .scopeExit _ _ n
  | .atomicBegin _ _ n | .atomicEnd n | .host _ _ _ _ _ n | .input _ n => now n
  | .call entry _ _ n | .start entry _ _ n _ => now n ∧ fresh entry
  | .tail entry _ _ => fresh entry
  | .overlap members _ n => now n ∧ ∀ e ∈ members, member e.1
  | .ret _ | .endExecution .. => True

theorem Control.LeadsTo.mono {now now' fresh fresh' member member' : P → Prop} (hn : ∀ p, now p → now' p)
    (hf : ∀ p, fresh p → fresh' p) (hm : ∀ p, member p → member' p) :
    ∀ {ctl : Control P}, ctl.LeadsTo now fresh member → ctl.LeadsTo now' fresh' member'
  | .goto _, h | .join _, h | .joinOne _ _, h | .create _ _ _ _ _, h | .share _ _ _, h | .close _ _ _, h
  | .scopeExit _ _ _, h | .atomicBegin _ _ _, h | .atomicEnd _, h | .host _ _ _ _ _ _, h | .input _ _, h => hn _ h
  | .call _ _ _ _, h | .start _ _ _ _ _, h => ⟨hn _ h.1, hf _ h.2⟩
  | .tail _ _ _, h => hf _ h
  | .overlap _ _ _, h => ⟨hn _ h.1, fun e he => hm _ (h.2 e he)⟩
  | .ret _, _ | .endExecution .., _ => trivial

namespace StandingFrames

open FrameStep StepWalk FrameReach EndOf

variable {K K' : ActId → P → Prop} {m n : Machine P} {s : StrandId} {x y : Strand P} {f : Frame P} {fs : List (Frame P)}

/-- A new activation is checked at the origin and number allocated by the
control. At a launch the entry at offset i goes to child started + i, in
either execution order. -/
def LeadsAt (K : ActId → P → Prop) (f : Frame P) (count : Counts)
    (old : List ActId) (added : List (StrandId × MemberKey)) : Control P → Prop
  | .call entry _ _ next =>
    K f.act next ∧ (let a : ActId := (f.origin, count.acts)
                    a ∉ old → firstAmong added a = false → K a entry)
  | .tail entry _ _ =>
    let a : ActId := (f.origin, count.acts)
    a ∉ old → firstAmong added a = false → K a entry
  | .start entry _ _ next _ =>
    K f.act next ∧ (let a : ActId := (f.origin ++ [count.started], 0)
                    a ∉ old → firstAmong added a = false → K a entry)
  | .overlap entries _ next =>
    K f.act next ∧ ∀ (i : Nat) e, entries[i]? = some e →
      let a : ActId := (f.origin ++ [count.started + i], 0)
      a ∉ old → firstAmong added a = true → K a e.1
  | ctl => ctl.LeadsTo (K f.act) (fun _ => False) (fun _ => False)

private theorem leadsAt_of_leadsTo {ctl : Control P} {count : Counts} {old : List ActId}
    {added : List (StrandId × MemberKey)} (h : ctl.LeadsTo (K f.act)
      (fun p => ∀ a, a ∉ old → firstAmong added a = false → K a p)
      (fun p => ∀ a, a ∉ old → firstAmong added a = true → K a p)) :
    LeadsAt K f count old added ctl := by
  cases ctl
  case call => exact ⟨h.1, h.2 _⟩
  case start => exact ⟨h.1, h.2 _⟩
  case tail => exact h _
  case overlap => exact ⟨h.1, fun _ e he => h.2 e (List.mem_of_getElem? he) _⟩
  all_goals exact h

/-- Each of a strand's frames is at a point of `K`, the running one where it
goes on. -/
def At (K : ActId → P → Prop) (x : Strand P) : Prop := ∀ g ∈ x.facing, K g.act g.point

def On (K : ActId → P → Prop) (m : Machine P) : Prop := ∀ y ∈ m.strands, At K y

/-- Every strand but `s` is at points of `K`. -/
def Beside (K : ActId → P → Prop) (s : StrandId) (m : Machine P) : Prop := ∀ y ∈ m.strands, y.id ≠ s → At K y

private theorem cons {Q : Frame P → Prop} (hf : Q f) (hfs : ∀ g ∈ fs, Q g) : ∀ g ∈ f :: fs, Q g :=
  List.forall_mem_cons.mpr ⟨hf, hfs⟩

theorem at_run (mode : x.mode = .run) (h : ∀ g ∈ x.frames, K g.act g.point) : At K x := by
  unfold At Strand.facing
  rw [mode]
  exact h

theorem at_wait {p : P} (mode : x.mode.onward = some p) (frames : x.frames = f :: fs) (hf : K f.act p)
    (hfs : ∀ g ∈ fs, K g.act g.point) : At K x := by
  unfold At Strand.facing
  rw [mode, frames]
  exact cons (Q := fun g => K g.act g.point) hf hfs

private theorem at_alike (h : At K x) (frames : y.frames = x.frames) (mode : y.mode.onward = x.mode.onward) : At K y := by
  unfold At Strand.facing
  rw [mode, frames]
  exact h

/-- A strand that has waited goes on where it was to. -/
private theorem at_goto {p : P} (h : At K x) (on : x.mode.onward = some p) (frames : y.frames = x.frames)
    (run : y.mode = .run) : At K (y.goto p) := by
  unfold At Strand.facing at h
  rw [on] at h
  unfold Strand.goto
  split
  · rename_i g rest eq
    rw [frames] at eq
    rw [eq] at h
    exact at_run run h
  · rename_i eq
    exact at_run run fun g hg => by rw [eq] at hg; cases hg

private theorem ended_emit (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).ended = m.ended := by
  unfold Machine.emit
  split <;> rfl

theorem facing_frame {g : Frame P} (h : g ∈ x.facing) : ∃ g' ∈ x.frames, g'.act = g.act := by
  unfold Strand.facing facingOf at h
  split at h
  · rename_i g' rest _ eq
    rcases List.mem_cons.mp h with rfl | old
    · exact ⟨g', by rw [eq]; exact List.mem_cons_self, rfl⟩
    · exact ⟨g, by rw [eq]; exact List.mem_cons_of_mem _ old, rfl⟩
  · cases h
  · exact ⟨g, h, rfl⟩

theorem Beside.keep (h : Beside K s m) (same : n.strands = m.strands) : Beside K s n := by
  intro y hy
  rw [same] at hy
  exact h y hy

theorem Beside.set (h : Beside K s m) (id : x.id = s) (hx : At K x) : On K (m.setStrand x) := by
  intro y hy
  obtain ⟨z, hz, e⟩ := List.mem_map.mp hy
  split at e
  · exact e ▸ hx
  · rename_i ne
    subst e
    exact h _ hz fun eq => ne (by simp [eq, id])

theorem On.beside (h : On K m) : Beside K s m := fun y hy _ => h y hy

theorem Beside.append (h : Beside K s m) (more : n.strands = m.strands ++ [x]) (hx : At K x) : Beside K s n := by
  intro y hy ne
  rw [more] at hy
  rcases List.mem_append.mp hy with old | new
  · exact h y old ne
  · rw [List.mem_singleton.mp new]
    exact hx

private theorem one {p : P} {act : ActId} {o : StrandId} (h : K act p) :
    ∀ g ∈ ([{ point := p, act, origin := o }] : List (Frame P)), K g.act g.point := by
  intro g hg
  rw [List.mem_singleton.mp hg]
  exact h

/-! ## The members a site begins -/

private theorem next_started (m : Machine P) (o : StrandId) {n : Machine P}
    (h : ∀ y, n.counts y =
      if y = o then { m.counts o with started := (m.counts o).started + 1 } else m.counts y) :
    (n.counts o).started = (m.counts o).started + 1 := by
  rw [h o, ite_eq_left rfl]

theorem launch_members (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P),
      ∃ D, (startMembers m s o site cells r i entries).1.members = m.members ++ D ∧
        ∀ j, (m.counts o).started ≤ j → j < (m.counts o).started + entries.length → ∃ k, (o ++ [j], k) ∈ D
  | [], i, m => ⟨[], by simp [startMembers], fun j lo hi => by simp at hi; omega⟩
  | (entry, args) :: rest, i, m => by
    obtain ⟨D, eq, all⟩ := launch_members s o site cells r rest (i + 1) (startNext m s o site cells r i entry args)
    have count := next_started m o (startNext_counts m s o site cells r i entry args)
    have added : (startNext m s o site cells r i entry args).members =
        m.members ++ [(o ++ [(m.counts o).started], { origin := o, site, index := i, taken := true })] := by
      unfold startNext
      rw [FrameSample.emit_members]
      rfl
    refine ⟨_ :: D, by rw [startMembers_cons, eq, added, List.append_assoc]; rfl, fun j lo hi => ?_⟩
    rw [List.length_cons] at hi
    by_cases first : j = (m.counts o).started
    · subst first
      exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨k, mem⟩ := all j (by omega) (by omega)
      exact ⟨k, List.mem_cons_of_mem _ mem⟩

private theorem launch (s' o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P), Beside K s m →
      (∀ (j : Nat) e, entries[j]? = some e → K (o ++ [(m.counts o).started + j], 0) e.1) →
      Beside K s (startMembers m s' o site cells r i entries).1
  | [], _, _, h, _ => h
  | (entry, args) :: rest, i, m, h, good => by
    have count := next_started m o (startNext_counts m s' o site cells r i entry args)
    rw [startMembers_cons]
    refine launch s' o site cells r rest (i + 1) _ ?_ ?_
    · unfold startNext
      refine Beside.keep ?_ (Machine.emit_strands _ _ _)
      exact h.append rfl (at_run rfl (one (good 0 _ rfl)))
    intro j e he
    rw [count, Nat.add_assoc, Nat.add_comm 1 j]
    exact good (j + 1) e (by simpa using he)

theorem inOrder_members (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P),
      ∃ D, (inOrderMembers m o site i entries).1.members = m.members ++ D ∧
        ∀ j, (m.counts o).started ≤ j → j < (m.counts o).started + entries.length → ∃ k, (o ++ [j], k) ∈ D
  | [], i, m => ⟨[], by simp [inOrderMembers], fun j lo hi => by simp at hi; omega⟩
  | (entry, args) :: rest, i, m => by
    obtain ⟨D, eq, all⟩ := inOrder_members o site rest (i + 1) (inOrderNext m o site i args)
    have count := next_started m o (inOrderNext_counts m o site i args)
    have added : (inOrderNext m o site i args).members =
        m.members ++ [(o ++ [(m.counts o).started], { origin := o, site, index := i, taken := false })] := rfl
    refine ⟨_ :: D, by rw [inOrderMembers_cons, eq, added, List.append_assoc]; rfl, fun j lo hi => ?_⟩
    rw [List.length_cons] at hi
    by_cases first : j = (m.counts o).started
    · subst first
      exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨k, mem⟩ := all j (by omega) (by omega)
      exact ⟨k, List.mem_cons_of_mem _ mem⟩

private theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (i : Nat) (m : Machine P),
      (∀ (j : Nat) e, entries[j]? = some e → K (o ++ [(m.counts o).started + j], 0) e.1) →
      ∀ g ∈ (inOrderMembers m o site i entries).2, K g.act g.point
  | [], _, _, _ => fun _ hg => by cases hg
  | (entry, args) :: rest, i, m, good => by
    have count := next_started m o (inOrderNext_counts m o site i args)
    rw [inOrderMembers_cons]
    refine cons (Q := fun g => K g.act g.point) (good 0 _ rfl)
      (inOrder o site rest (i + 1) _ ?_)
    intro j e he
    rw [count, Nat.add_assoc, Nat.add_comm 1 j]
    exact good (j + 1) e (by simpa using he)

/-! ## A control -/

/-- What the row of `f` led to holds of the strand that ran it, and of those
it began. `old` are the activations there were before the step. -/
private theorem control {env : Env} {st : Strand P} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    {old : List ActId} (beside : Beside K s m) (id : st.id = s) (run : st.mode = .run) (frames : st.frames = f :: fs)
    (callers : ∀ g ∈ fs, K g.act g.point)
    (acts : ∀ act ∈ old, act.2 < (m.counts act.1).acts ∧ Lineage.Reserved m act.1)
    (leads : LeadsAt K f (m.counts f.origin) old (n.members.drop m.members.length) ctl)
    (h : applyControl env m st f fs ctl accs eff = .next n e) : n.ended ≠ none ∨ On K n := by
  have above : ∀ {g : Frame P}, K g.act g.point → ∀ x ∈ g :: fs, K x.act x.point := fun hg =>
    cons (Q := fun g => K g.act g.point) hg callers
  have called : (f.origin, (m.counts f.origin).acts) ∉ old := fun mem => Nat.lt_irrefl _ (acts _ mem).1
  have begun : ∀ j, (m.counts f.origin).started ≤ j → (f.origin ++ [j], 0) ∉ old := fun j low mem =>
    Nat.not_lt_of_le low ((acts _ mem).2 _ _ (List.prefix_refl _))
  have none_new : (¬∃ members cells next, ctl = .overlap members cells next) →
      ∀ act, firstAmong (n.members.drop m.members.length) act = false := by
    intro site act
    have same : n.members = m.members := congrArg (·.2.1) (applyControl_sites h site)
    rw [same, List.drop_length]
    simp [firstAmong]
  have new_ : ∀ {D : List (StrandId × MemberKey)} {act : ActId}, n.members = m.members ++ D → act.2 = 0 →
      (∃ k, (act.1, k) ∈ D) → firstAmong (n.members.drop m.members.length) act = true := by
    rintro D act eq zero ⟨k, mem⟩
    rw [eq, List.drop_left]
    simp only [firstAmong, zero, beq_self_eq_true, Bool.true_and, List.any_eq_true, beq_iff_eq]
    exact ⟨_, mem, rfl⟩
  cases ctl <;> simp only [applyControl] at h
  case goto next =>
    cases h
    exact .inr (beside.set id (at_run run (above leads)))
  case call entry args dests resume =>
    have fresh := none_new (by rintro ⟨_, _, _, eq⟩; cases eq)
    have entered := leads.2 called (fresh _)
    cases h
    refine .inr (Beside.set (beside.keep (by simp only [OwnStep.setCounts_strands, Machine.emit_strands])) id
      (at_run run ?_))
    exact cons (Q := fun g => K g.act g.point) entered (above leads.1)
  case ret results =>
    split at h
    · cases h
    split at h
    · cases h
      exact .inl fun eq => by
        have none_ := (ended_emit _ _ _).symm.trans eq
        exact absurd none_ (Option.some_ne_none _)
    cases fs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · split at h
        · cases h
        · split at h
          · split at h
            · split at h
              · rename_i hw
                cases h
                exact .inr (Beside.set (beside.keep (lifecycleWrite_strands hw)) id (at_run run (fun _ hx => by cases hx)))
              · cases h
            · cases h
          · cases h
      · cases h
        exact .inr (Beside.set (beside.keep (Machine.lastReturn_strands _ _ _)) id (at_run run (fun _ hx => by cases hx)))
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · rename_i hw
        cases h
        exact .inr (Beside.set (beside.keep ((writePairs_strands hw).trans (Machine.emit_strands _ _ _))) id
          (at_run run callers))
      · cases h
  case tail entry args rel =>
    have fresh := none_new (by rintro ⟨_, _, _, eq⟩; cases eq)
    have entered := leads called (fresh _)
    split at h
    · cases h
    split at h
    · cases h
    cases h
    exact .inr (Beside.set (beside.keep (by simp only [OwnStep.setCounts_strands, Machine.emit_strands])) id
      (at_run run (above entered)))
  case start entry args dest next walk =>
    have fresh := none_new (by rintro ⟨_, _, _, eq⟩; cases eq)
    have entered := leads.2 (begun _ (Nat.le_refl _)) (fresh _)
    cases h
    refine .inr (Beside.set (Beside.keep ?_ (Machine.emit_strands _ _ _)) id (at_run run (above leads.1)))
    exact beside.append rfl (at_run rfl (one entered))
  case join next =>
    cases h
    exact .inr (beside.set id (at_wait rfl rfl leads callers))
  case joinOne dest next =>
    split at h
    · cases h
      exact .inr (beside.set id (at_wait rfl rfl leads callers))
    · cases h
  case overlap members cells next =>
    have count : ∀ k : Counts, k.started = (m.counts f.origin).started →
        ((m.setCounts f.origin k).counts f.origin).started = (m.counts f.origin).started := by
      intro k eq
      rw [Lineage.countsSet, ite_eq_left rfl, eq]
    have count := count { m.counts f.origin with sites := (m.counts f.origin).sites + 1 } rfl
    split at h
    · cases h
      obtain ⟨D, added, all⟩ := launch_members st.id f.origin (m.counts f.origin).sites cells st.reach members 0
        (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
      rw [count] at all
      refine .inr (Beside.set (x := { st with mode := _ }) ?_ id (at_wait rfl frames leads.1 callers))
      refine launch _ _ _ _ _ members 0 _ (beside.keep rfl) ?_
      intro i e he
      rw [count]
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp he
      exact leads.2 i e he (begun _ (Nat.le_add_right _ _))
        (new_ added rfl (all _ (Nat.le_add_right _ _) (Nat.add_lt_add_left lt _)))
    · cases h
      obtain ⟨D, added, all⟩ := inOrder_members f.origin (m.counts f.origin).sites members 0
        (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
      rw [count] at all
      refine .inr (Beside.set (Beside.keep beside ?_) id (at_run run fun g hg => ?_))
      · exact (Machine.emit_strands _ _ _).trans
          ((OwnStep.inOrderMembers_strands _ _ _ (m.setCounts _ _) _).trans rfl)
      rcases List.mem_append.mp hg with member | old
      · refine inOrder _ _ members 0 _ ?_ g member
        intro i e he
        rw [count]
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp he
        exact leads.2 i e he (begun _ (Nat.le_add_right _ _))
          (new_ ((FrameSample.emit_members _ _ _).trans added) rfl
            (all _ (Nat.le_add_right _ _) (Nat.add_lt_add_left lt _)))
      · exact above (g := { f with point := next }) leads.1 g old
  case create kind walk value dest next =>
    split at h
    · rename_i hc
      cases h
      exact .inr (Beside.set (beside.keep ((OwnStep.setCounts_strands _ _ _).trans (create_strands hc))) id
        (at_run run (above leads)))
    · cases h
  case share o dest next =>
    split at h
    · rename_i hc
      cases h
      exact .inr (Beside.set (beside.keep (OwnStep.share_strands hc)) id (at_run run (above leads)))
    · cases h
  case close handle dest next =>
    split at h
    · rename_i hc
      cases h
      exact .inr (Beside.set (beside.keep (OwnStep.close_strands hc)) id (at_run run (above leads)))
    · cases h
  case scopeExit ends rel next =>
    split at h
    · cases h
      refine .inr (Beside.set (beside.keep ?_) id (at_run run (above leads)))
      split
      · rfl
      · exact Machine.emit_strands _ _ _
    · cases h
  case atomicBegin target header next =>
    split at h
    · cases h
    · split at h
      · rename_i hb
        cases h
        exact .inr (Beside.set (beside.keep (OwnStep.begins_strands hb)) id (at_wait rfl frames leads callers))
      · cases h
  case atomicEnd next =>
    split at h
    · rename_i hc
      cases h
      exact .inr (Beside.set (beside.keep (OwnStep.complete_strands _ hc)) id (at_run run (above leads)))
    · cases h
  case host fn args waits dest writes next =>
    split at h
    · split at h
      · cases h
      · cases h
        refine .inr (Beside.set ?_ id ?_)
        · exact Beside.keep beside ((Machine.emit_strands (m.setCounts _ _) _ _).trans rfl)
        exact at_wait rfl rfl (f := { f with point := next }) leads callers
    · split at h
      · cases h
      · rename_i hp
        split at h
        · rename_i hw
          cases h
          exact .inr (Beside.set (beside.keep ((lifecycleWrite_strands hw).trans
            ((writePairs_strands hp).trans (Machine.emit_strands _ _ _)))) id (at_run run (above leads)))
        · cases h
  case input dest next =>
    split at h
    · rename_i hw
      cases h
      exact .inr (Beside.set (beside.keep ((OwnStep.setCounts_strands _ _ _).trans (lifecycleWrite_strands hw))) id
        (at_run run (above leads)))
    · cases h
  case endExecution fn args status =>
    split at h
    · cases h
    · cases h
      exact .inl fun eq => by
        have none_ := (ended_emit _ _ _).symm.trans eq
        exact absurd none_ (Option.some_ne_none _)

/-! ## A step -/

private theorem owed {st : Strand P} {p : Pending} {e : List Effect} (on : On K m) (hs : At K st)
    (h : pendingStep m st p = .next n e) : On K n := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i hr
      cases h
      exact Beside.set (s := st.id) (on.beside.keep (release_strands hr)) rfl (at_alike hs rfl rfl)
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i hr
      cases h
      exact Beside.set (s := st.id) (on.beside.keep (endOfLife_strands hr)) rfl (at_alike hs rfl rfl)
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact Beside.set (s := st.id) (on.beside.keep (Machine.emit_strands _ _ _)) rfl (at_alike hs rfl rfl)

private theorem owns {g : Frame P} (h : g ∈ x.frames) : g.act ∈ FrameReach.owned x :=
  List.mem_append_left _ (List.mem_map.mpr ⟨key g, List.mem_map.mpr ⟨g, h, rfl⟩, rfl⟩)

variable [Code C P] {c : C} {env : Env}

private theorem own {e : List Effect} (struct : Struct m) (h : stepStrand c env m s = .next n e) (on : On K m)
    (kept : rowFrame? m (.strand s) = none → ∀ act p, K act p → K' act p)
    (others : ∀ f, rowFrame? m (.strand s) = some f → ∀ act p, act ∈ m.store.acts → act ≠ f.act → K act p → K' act p)
    (row : ∀ f, rowFrame? m (.strand s) = some f → f.act ∈ m.store.acts → K f.act f.point →
      ∀ st, m.strand? s = some st → ∀ t evs ctl,
        execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl →
        LeadsAt K' f (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl) : n.ended ≠ none ∨ On K' n := by
  obtain ⟨hend, ⟨x, look, live⟩, room⟩ := stepStrand_next_shape h
  have hx : x ∈ m.strands := List.mem_of_find?_eq_some look
  have named : x.id = s := by simpa using List.find?_some look
  simp only [stepStrand, hend, look, live, room, Bool.false_eq_true, ↓reduceIte] at h
  have frame : rowFrame? m (.strand s) = match x.pending, x.mode with
      | [], .run => x.frames.head?
      | _, _ => none := by
    simp only [rowFrame?, look, Option.bind_some]
    cases x.pending <;> cases x.mode <;> rfl
  -- No row runs.
  have all : rowFrame? m (.strand s) = none → On K' m := fun none_ y hy g hg => kept none_ _ _ (on y hy g hg)
  cases hp : x.pending with
  | cons p ps =>
    rw [hp] at h frame
    dsimp only at h
    have on := all frame
    exact .inr (owed on (by exact at_alike (on x hx) rfl rfl) h)
  | nil =>
    rw [hp] at h frame
    cases hm : x.mode with
    | run =>
      rw [hm] at h frame
      dsimp only at h
      unfold rowStep at h
      split at h
      · cases h
      · rename_i f fs frames
        have frames : x.frames = f :: fs := frames
        have frame : rowFrame? m (.strand s) = some f := by rw [frame, frames]; rfl
        have mine : ∀ g ∈ x.frames, K g.act g.point := by
          have := on x hx
          unfold At Strand.facing at this
          rw [hm] at this
          exact this
        have other : ∀ g ∈ fs, g.act ≠ f.act := by
          have nd := struct.once x hx
          unfold FrameReach.owned FrameReach.keys at nd
          rw [frames] at nd
          have nd := (List.nodup_append.mp nd).1
          simp only [List.map_cons, List.nodup_cons] at nd
          intro g hg eq
          exact nd.1 (List.mem_map.mpr ⟨key g, List.mem_map.mpr ⟨g, hg, rfl⟩, eq⟩)
        split at h
        · cases h
        · rename_i t evs ctl ran
          obtain ⟨stamp, windows, h⟩ := Machine.stamped h
          have members : (m.afterStampedRow x.id t evs stamp).members = m.members := by
            rw [Machine.afterStampedRow_eq]
            exact Machine.members_of_kept ((EndOf.noteClaims_kept _ _).trans (EndOf.emit_kept _ _ _))
          have counts : ∀ o, (m.afterStampedRow x.id t evs stamp).counts o = m.counts o := fun o => by
            (rw [Machine.afterStampedRow_eq, Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl
          have strands : (m.afterStampedRow x.id t evs stamp).strands = m.strands := by
            (rw [Machine.afterStampedRow_eq, Machine.noteClaims_strands, Machine.emit_strands]) <;> rfl
          have here : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
          have alive := struct.alive x hx _ (owns here)
          have leads := row f frame alive (mine f here) x look t evs ctl ran
          refine control (s := s) (old := m.store.acts) (K := K') ?_ (by exact named) (by first | exact hm | rfl)
            (by exact frames)
            (fun g hg => ?_) (fun act ha => ?_) (by rw [members, counts]; exact leads) h
          · refine Beside.keep (m := m) (fun y hy ne g hg => ?_) strands
            obtain ⟨g', hg', same⟩ := facing_frame hg
            refine others f frame _ _ (same ▸ struct.alive y hy _ (owns hg')) (fun eq => ne ?_) (on y hy g hg)
            have mem : f.act ∈ FrameReach.owned x := owns (by rw [frames]; exact List.mem_cons_self)
            have := (struct.apart x hx y hy _ mem).1 _ (owns hg') (by rw [same, eq])
            rw [← this, named]
          · have hg' : g ∈ x.frames := by rw [frames]; exact List.mem_cons_of_mem _ hg
            exact others f frame _ _ (struct.alive x hx _ (owns hg')) (other g hg) (mine g hg')
          · obtain ⟨lt, reserved⟩ := struct.inv.acts act ha
            rw [counts]
            exact ⟨lt, fun o i pre => by rw [counts]; exact reserved o i pre⟩
    | joining ids cells next =>
      rw [hm] at h frame
      have on := all frame
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hr
          split at h
          · rename_i hj
            cases h
            refine .inr (Beside.set (s := s) (on.beside.keep ?_) (goto_id.trans named)
              (at_goto (on x hx) (by rw [hm]; rfl) rfl rfl))
            exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ hj).trans
              ((OwnStep.reduceCells_strands _ hr).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    | host k dest writes next produced =>
      rw [hm] at h frame
      have on := all frame
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hw
          cases h
          exact .inr (Beside.set (s := s) (on.beside.keep ((lifecycleWrite_strands hw).trans (Machine.emit_strands _ _ _)))
            (goto_id.trans named) (at_goto (on x hx) (by rw [hm]; rfl) rfl rfl))
        · cases h
    | atomic o a seen next =>
      rw [hm] at h frame
      have on := all frame
      have onward : x.mode.onward = some next := by rw [hm]; rfl
      dsimp only at h
      simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact .inr (Beside.set (s := s) (on.beside.keep (Machine.emit_strands _ _ _)) (goto_id.trans named)
             (at_goto (on x hx) onward rfl rfl)))
        | (cases h
           exact .inr (Beside.set (s := s) (on.beside.keep (Machine.emit_strands _ _ _)) named
             (at_alike (on x hx) rfl onward.symm)))
        | (cases h
           exact .inr (Beside.set (s := s) on.beside named (at_alike (on x hx) rfl onward.symm)))
where
  goto_id {st : Strand P} {next : P} : (Strand.goto st next).id = st.id := by
    unfold Strand.goto
    split <;> rfl

/-- A step from a machine whose every frame is at a point of `K` ends the
execution or leaves every frame at one of `K'`, where an activation that runs
no row keeps `K` as `K'`, and the row of the one that does leads to points of
`K'`: for itself, for an activation it begins, and for the first of each
member it begins. -/
theorem stepAtFrame {src : StepSource} (reach : Reaches c env (Machine.start c) m) (h : stepAt c env m src = some n)
    (on : On K m) (kept : rowFrame? m src = none → ∀ act p, K act p → K' act p)
    (others : ∀ f, rowFrame? m src = some f → ∀ act p, act ∈ m.store.acts → act ≠ f.act → K act p → K' act p)
    (row : ∀ f, rowFrame? m src = some f → f.act ∈ m.store.acts → K f.act f.point →
      ∀ s, src = .strand s → ∀ st, m.strand? s = some st → ∀ t evs ctl,
        execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl →
        LeadsAt K' f (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl) : n.ended ≠ none ∨ On K' n := by
  cases src with
  | strand s =>
    simp only [stepAt] at h
    obtain ⟨n', e, raw⟩ := stepBy_next h
    have eq := ReplaySteps.commitOf h raw
    subst eq
    rcases own (struct_reaches reach) raw on kept others (fun f hf ha hk => row f hf ha hk s rfl) with ended | all
    · exact .inl ended
    · exact .inr all
  | host s =>
    have on : On K' m := fun y hy g hg => kept rfl _ _ (on y hy g hg)
    simp only [stepAt] at h
    split at h <;> try contradiction
    unfold produceStep at h
    split at h <;> try contradiction
    rename_i st look
    have named : st.id = s := by simpa using List.find?_some look
    have hs : At K' st := on st (List.mem_of_find?_eq_some look)
    split at h <;> try contradiction
    rename_i k dest writes next waits
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i b made
    cases h
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok u =>
      change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      refine .inr (Beside.set (s := s) (m := u.markHost m.trace.size) (on.beside.keep ?_) named
        (at_alike hs rfl (by rw [waits]; rfl)))
      exact (writePairs_strands hpairs).trans (Machine.emit_strands _ _ _)
  | terminate =>
    simp only [stepAt] at h
    split at h <;> try contradiction
    unfold terminateStep at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact .inl (Option.some_ne_none _)

/-- A step from a machine whose every frame is at a point of `K` ends the
execution or leaves every frame at one of `K'`, where an activation that runs
no row keeps `K` as `K'`, and the row of the one that does leads to points of
`K'`: for itself, for an activation it begins, and for the first of each
member it begins. -/
theorem step {src : StepSource} (reach : Reaches c env (Machine.start c) m) (h : stepAt c env m src = some n)
    (on : On K m) (kept : rowFrame? m src = none → ∀ act p, K act p → K' act p)
    (others : ∀ f, rowFrame? m src = some f → ∀ act p, act ∈ m.store.acts → act ≠ f.act → K act p → K' act p)
    (row : ∀ f, rowFrame? m src = some f → f.act ∈ m.store.acts → K f.act f.point →
      RowFinishes (Control.LeadsTo (K' f.act)
      (fun p => ∀ act, act ∉ m.store.acts → firstAmong (n.members.drop m.members.length) act = false → K' act p)
      (fun p => ∀ act, act ∉ m.store.acts → firstAmong (n.members.drop m.members.length) act = true → K' act p))
      (Code.rowAt c f.point f.act)) : n.ended ≠ none ∨ On K' n := by
  refine stepAtFrame reach h on kept others ?_
  intro f frame alive here s _ st _ t evs ctl ran
  exact leadsAt_of_leadsTo (own_execRow_finishes st.reach (row f frame alive here) ran)

end StandingFrames
end Kernel
