module

public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.ReplayControl
public import Whitefoot.ConcurrencyProof.ReplayPlaces

/-! # Pending changes on the starter's way to a replay cut

A taken member begins with an empty list. In its isolated execution every
entry names a frame waiting for a call in its own origin. This also applies
to the starter while it runs earlier siblings in order.
-/

@[expose] public section


namespace Kernel.ReplayWindows

open ReplayPlaces

variable {C P : Type} [Code C P] {c : C} {env : Env} {y : StrandId}

def At (m : Machine P) (id : StrandId) : Prop :=
  ∃ s, m.strand? id = some s ∧ s.mode = .run ∧ s.member = true ∧
    ∀ x ∈ s.windows, WaitingWindow x.1 s.frames

private theorem advance {m m' : Machine P} (rows : SoloRow c env m y)
    (prior : At m y) (step : stepBy c env.solo m y = some m') : At m' y := by
  obtain ⟨s, look, mode, member, waiting⟩ := prior
  obtain ⟨n, e, raw, rfl⟩ := ReplayControl.soloStepBy step
  obtain ⟨hend, ⟨t, found, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : s = t := Option.some.inj (look.symm.trans found)
  have set : ∀ r : Strand P, n.strands = Strands.setL m.strands r → r.id = s.id →
      r.mode = .run → r.member = true → (∀ x ∈ r.windows, WaitingWindow x.1 r.frames) →
      At (commit n e) y :=
    fun r eq id run child keys => ⟨r, ReplaySteps.found look (id.trans (ReplaySteps.foundId look)) eq,
      run, child, keys⟩
  cases hp : s.pending with
  | cons p ps =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩ <;>
      exact set _ eq rfl mode member waiting
  | nil =>
    cases frames : s.frames with
    | nil =>
      rw [stepStrand_row hend look active room hp mode] at raw
      simp [rowStep, frames] at raw
    | cons f fs =>
      obtain ⟨store, evs, ctl, row, control⟩ := ReplaySteps.rowRaw raw look hp mode frames
      obtain ⟨now, _, _, notEnd⟩ := rows s f fs store evs ctl look mode hp frames row
      rw [frames] at waiting
      by_cases returned : ∃ r, ctl = .ret r
      · obtain ⟨r, rfl⟩ := returned
        let running := windowStrand { s with steps := s.steps + 1 } fs (.ret r)
          (windowBoundary c m.store store s f fs (.ret r))
        rcases ReplaySteps.ret_member (st := running) member control with
          same | ⟨empty, res, eq⟩ | ⟨g, gs, tail, eq⟩
        · rw [ReplaySteps.stamped_strands] at same
          exact ⟨s, (ReplayControl.strand?_congr same y).trans look, mode, member,
            by rw [frames]; exact waiting⟩
        · subst fs
          rw [ReplaySteps.stamped_strands] at eq
          refine set _ eq rfl mode member ?_
          intro x hx
          exact (waiting x hx).single.elim
        · subst fs
          rw [ReplaySteps.stamped_strands] at eq
          refine set _ eq rfl mode member ?_
          intro x hx
          exact waitingWindowReturn (z := []) c m.store store s f g gs [] r List.nil_prefix
            (fun _ h => by cases h) (fun a ha _ => waiting a ha) x
            (by rw [List.append_nil]; exact hx) List.nil_prefix
      · obtain ⟨E, shape⟩ := ReplayEffects.controlEffect_some f
          ((m.afterStampedRow s.id store evs (rowStamp c m store s f fs ctl)).counts f.origin)
          now notEnd (fun r eq => returned ⟨r, eq⟩)
        obtain ⟨eq, _⟩ := ReplayEffects.local_moves (env := env.solo) (fun _ _ => rfl) shape control
        rw [ReplaySteps.stamped_strands] at eq
        refine set _ eq rfl mode member ?_
        intro x hx
        exact waitingWindowEffect (z := []) c m.store store s f fs [] ctl shape List.nil_prefix
          (fun _ h => by cases h) (fun a ha _ => waiting a ha) x
          (by rw [List.append_nil]; exact hx) List.nil_prefix

theorem receiver {a : ActId} {fs : List (Frame P)} (key : WaitingWindow a fs) :
    ∃ g ∈ fs.tail, a = g.act := by
  induction key with
  | here _ eq => exact ⟨_, List.mem_cons_self, eq⟩
  | under _ ih =>
    obtain ⟨g, mem, eq⟩ := ih
    exact ⟨g, List.mem_of_mem_tail mem, eq⟩

theorem waiting {m start q : Machine P} {k : MemberKey}
    (birth : MemberStart c env m y k start)
    (path : StepsAlone c env.solo y (fun _ => True) start q)
    (rows : ∀ w, StepsAlone c env.solo y (fun _ => True) start w → SoloRow c env w y)
    {s : Strand P} (look : q.strand? y = some s) :
    ∀ x ∈ s.windows, WaitingWindow x.1 s.frames := by
  obtain ⟨_, src, reached, step, _, fresh, mem, taken⟩ := birth
  obtain ⟨t, found, mode, member, empty⟩ :=
    Birth.bornWindows (src := .strand src) reached step mem fresh taken
  have initial : At start y := ⟨t, found, mode, member, by simp [empty]⟩
  have along : ∀ {a b}, StepsAlone c env.solo y (fun _ => True) a b →
      StepsAlone c env.solo y (fun _ => True) start a → At a y → At b y := by
    intro a b steps
    induction steps with
    | refl => exact fun _ ok => ok
    | step _ _ _ _ move _ ih =>
      intro past ok
      exact ih (ReplayControl.snoc past trivial move) (advance (rows _ past) ok move)
  obtain ⟨u, hu, _, _, keys⟩ := along path (.refl _) initial
  obtain rfl : s = u := Option.some.inj (look.symm.trans hu)
  exact keys

end Kernel.ReplayWindows
