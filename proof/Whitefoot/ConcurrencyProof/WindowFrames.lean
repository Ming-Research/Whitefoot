module

public import Whitefoot.Interpreter

/-! Window notifications refer to frames present before the step. -/

@[expose] public section

namespace Kernel

variable {C P : Type} {m : Machine P} {s : StrandId}

def WindowWaiter (m : Machine P) (s : StrandId) (r : ActId) : Prop :=
  ∃ t y, m.strand? t = some y ∧ r ∈ y.frames.map Frame.act ∧
    (t = s ∨ ∃ ids cells next, y.mode = .joining ids cells next)

def WindowLocated (m : Machine P) (s : StrandId) : EvKind → Prop
  | .window b =>
    (b.delivered = true → ∃ x, m.strand? s = some x ∧ x.mode = .run ∧
      b.caller ∈ x.frames.map Frame.act) ∧
    ∀ r ∈ b.receivers, WindowWaiter m s r
  | _ => True

private theorem live_waiter (o : StrandId) (r : ActId) (mem : r ∈ m.liveWindows s o) :
    WindowWaiter m s r := by
  obtain ⟨i, _, frames⟩ := List.mem_flatMap.mp mem
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp frames
  have inside := (List.mem_filter.mp hf).1
  unfold Machine.windowStack at inside
  split at inside
  · cases inside
  · rename_i x look
    split at inside
    · rename_i same
      exact ⟨_, x, look, List.mem_map_of_mem inside, .inl (eq_of_beq same)⟩
    · cases mode : x.mode <;> rw [mode] at inside
      case joining ids cells next =>
        exact ⟨_, x, look, List.mem_map_of_mem inside, .inr ⟨ids, cells, next, mode⟩⟩
      all_goals cases inside

private theorem launch_waiter (fuel : Nat) (o : StrandId) (r : ActId)
    (mem : r ∈ (launchCallers m.windowMember (m.liveWindows s) fuel o).2.2) :
    WindowWaiter m s r := by
  induction fuel generalizing o with
  | zero => cases mem
  | succ n ih =>
    simp only [launchCallers] at mem
    split at mem
    · cases mem
    · generalize recEq : launchCallers m.windowMember (m.liveWindows s) n o.dropLast = previous at mem
      obtain ⟨now, later, receivers⟩ := previous
      cases live : m.liveWindows s o.dropLast with
      | nil =>
        simp [live] at mem
      | cons head rest =>
        have earlier : r ∈ receivers → WindowWaiter m s r := by
          intro hr
          apply ih o.dropLast
          rw [recEq]
          exact hr
        cases rest with
        | nil =>
          simp only [live] at mem
          exact earlier mem
        | cons next more =>
          simp only [live] at mem
          rcases List.mem_append.mp mem with first | prior
          · apply live_waiter o.dropLast
            rw [live]
            exact List.mem_cons_of_mem _ first
          · exact earlier prior

private theorem published_located {x : Strand P} (look : m.strand? s = some x)
    (mode : x.mode = .run) (f : Frame P) (fs : List (Frame P)) (frames : x.frames = f :: fs)
    (extent : Place → Option WindowExtent) (ctl : Control P) (raw : Option WindowBoundary)
    (b : WindowBoundary)
    (hb : (publishedWindow m.windowMember (m.liveWindows s) m.store.windowHolders m.memberWindows
      extent f.origin fs ctl raw).boundary = some b) : WindowLocated m s (.window b) := by
  simp only [publishedWindow] at hb
  split at hb
  · cases hb
  · cases fs with
    | nil => cases hb
    | cons g rest =>
      dsimp only at hb
      split at hb
      · cases hb
      · -- First the pending list, then whether the step publishes anything.
        split at hb
        all_goals
          split at hb
          · cases hb
          · generalize launch : launchCallers m.windowMember (m.liveWindows s) f.origin.length f.origin =
              result at hb
            obtain ⟨now, later, receivers⟩ := result
            cases hb
            constructor
            · intro _
              exact ⟨x, look, mode, by rw [frames]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
            · intro r hr
              apply launch_waiter f.origin.length f.origin
              rw [launch]
              change r ∈ (if (rest.takeWhile fun h => g.origin == h.origin).isEmpty then
                receivers else []) at hr
              split at hr
              · exact hr
              · cases hr

theorem rowStamp_located [Code C P] (c : C) (st : Strand P) (t : Store)
    {x : Strand P} (look : m.strand? s = some x) (mode : x.mode = .run)
    (id : st.id = s) (f : Frame P) (fs : List (Frame P)) (frames : x.frames = f :: fs)
    (ctl : Control P) (evs : List RowEvent) :
    ∀ k ∈ (rowStamp c m t st f fs ctl).kinds evs, WindowLocated m s k := by
  intro k hk
  rcases List.mem_append.mp hk with row | last
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp row
    cases e <;> exact True.intro
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp last
    have eq := Option.mem_toList.mp hb
    unfold rowStamp at eq
    rw [id] at eq
    exact published_located look mode f fs frames (windowChange t st) ctl
      (windowBoundary c m.store t st f fs ctl) b eq

end Kernel
