module

public import Whitefoot.CalleeSchedule

/-! # A caller's saved row while a call is on the stack -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep CallProof StrandOrigins

variable {c : Started SiteCode} {E : Env → Prop} {s y : StrandId} {a d : ActId}
  {x X : Strand SourcePt} {v : Option Kernel.Begun} {m : Machine SourcePt} {ty : SourceTyping}

abbrev actsOf (xs : Frames) := xs.map (·.act)

/-- A call pushes a second activation of the same origin. An ordered
launch pushes one frame per new origin, each numbered zero. -/
inductive Change (f : Frame SourcePt) (fs : Frames) (ctl : Control SourcePt) :
    List ActId → Prop where
  | stay : Change f fs ctl (f.act :: actsOf fs)
  | pop : Change f fs ctl (actsOf fs)
  | transfer (d : ActId) (same : d.1 = f.act.1) (pos : d.2 ≠ 0) : Change f fs ctl (d :: actsOf fs)
  | call (d : ActId) (same : d.1 = f.act.1) (pos : d.2 ≠ 0)
      (control : ∃ p args ds q, ctl = .call p args ds q) : Change f fs ctl (d :: f.act :: actsOf fs)
  | ordered (ds : List ActId) (zero : ∀ z ∈ ds, z.2 = 0)
      (apart : ∀ z ∈ ds, ∀ u ∈ f.act :: actsOf fs, z.1 ≠ u.1) :
      Change f fs ctl (ds ++ f.act :: actsOf fs)

theorem distinct (shape : FrameReach.Struct m) (look : m.strand? s = some x) :
    (actsOf x.frames).Nodup := by
  have nd := (List.nodup_append.mp (shape.once x (List.mem_of_find?_eq_some look))).1
  simpa [actsOf, FrameReach.keys, FrameReach.key, List.map_map, Function.comp_def] using nd

theorem Issued.change (i : Issued c E y a s v X) :
    Change i.head i.rest i.ctl (actsOf X.frames) := by
  obtain ⟨stamp, windows, n, eff, ok, done⟩ := ReplaySteps.rowNextOfWith i.step i.look i.ran.owes i.ran.mode
    i.ran.frames i.ran.row
  let u := i.before.afterStampedRow i.st.id i.store i.events stamp
  have out : n.strand? s = some X := by
    have h := i.result
    rw [done] at h
    exact h
  have look : u.strand? s = some i.st :=
    (strand?_same (ReplaySteps.stamped_strands _ _ _ _ _) s).trans i.look
  have set : ∀ {Z : Strand SourcePt}, n.strands = Strands.setL u.strands Z → Z.id = s → X = Z :=
    fun sh h => Option.some.inj (out.symm.trans (ReplaySteps.found look h sh))
  have id := found_id i.look
  have org := i.shape.org i.st (List.mem_of_find?_eq_some i.look) i.head
    (by rw [i.ran.frames]; exact List.mem_cons_self)
  have pos : (u.counts i.head.origin).acts ≠ 0 := by
    unfold u
    rw [ReplaySteps.stamped_counts]
    exact Nat.ne_of_gt (i.shape.inv.first _)
  generalize eq : X.frames = ys
  have turn := i.turn.frames
  rw [eq] at turn
  cases turn with
  | goes => exact .stay
  | returned => exact .pop
  | called g pt _ _ _ control =>
    obtain ⟨p, args, ds, q, h⟩ := control
    rw [h] at ok
    have change := set (Strands.call_strands ok) id
    rw [← eq, congrArg (·.frames) change]
    exact .call _ org.symm pos ⟨_, _, _, _, h⟩
  | replaced g _ _ _ control =>
    obtain ⟨p, args, rel, h⟩ := control
    rw [h] at ok
    have change := set (Strands.tail_strands ok) id
    rw [← eq, congrArg (·.frames) change]
    exact .transfer _ org.symm pos
  | members gs pt _ control =>
    obtain ⟨es, cells, q, h⟩ := control
    rw [h] at ok
    cases choice : i.env.overlap i.head.origin (u.counts i.head.origin).sites with
    | true =>
      have kept : X.frames = i.st.frames := by
        change applyControl i.env u _ _ _ _ _ _ = _ at ok
        simp only [applyControl, choice, ↓reduceIte] at ok
        cases ok
        obtain ⟨more, wide, _⟩ := FrameReach.startMembers_strands i.st.id i.head.origin
          (u.counts i.head.origin).sites cells i.st.reach es (Launch.incrementSite u i.head.origin) 0
        let ids := (startMembers (Launch.incrementSite u i.head.origin) i.st.id i.head.origin
          (u.counts i.head.origin).sites cells i.st.reach 0 es).2
        let Z := {i.st with steps := i.st.steps + 1, windows, mode := Mode.joining ids cells q}
        have pre := append_lookup (n := {u with strands := u.strands ++ more}) (more := more) rfl look
        have ex : X = Z := Option.some.inj (out.symm.trans (ReplaySteps.found pre
          (show Z.id = s from id) (congrArg (fun xs => Strands.setL xs Z) wide)))
        exact congrArg (·.frames) ex
      rw [← eq, kept, i.ran.frames]
      exact .stay
    | false =>
      have change := set (ReplaySteps.inOrder_strands choice ok) id
      rw [← eq, congrArg (·.frames) change]
      let pre := Launch.incrementSite u i.head.origin
      let ds := (inOrderMembers pre i.head.origin (u.counts i.head.origin).sites 0 es).2
      change Change _ _ _ (actsOf (ds ++ {i.head with point := q} :: i.rest))
      rw [actsOf, List.map_append]
      refine .ordered (actsOf ds) ?_ ?_
      · intro z hz
        obtain ⟨g, mem, rfl⟩ := List.mem_map.mp hz
        unfold ds at mem
        rw [ReplayEffects.inOrder_frames] at mem
        obtain ⟨_, _, e⟩ := ReplayEffects.orderedFrames_act _ _ _ g mem
        exact congrArg Prod.snd e
      · intro z hz d hd same
        obtain ⟨g, mem, rfl⟩ := List.mem_map.mp hz
        have no := (inOrder_new i.head.origin (u.counts i.head.origin).sites es pre 0 g mem).1
        have al : Allocated i.before d := by
          apply i.shape.allocated (List.mem_of_find?_eq_some i.look)
          apply List.mem_append_left
          simpa [FrameReach.keys, FrameReach.key, List.map_map, Function.comp_def, i.ran.frames, actsOf] using hd
        apply no
        rw [same]
        apply reservedGrow al.2
        intro o
        unfold pre Launch.incrementSite u
        rw [Lineage.countsSet]
        split
        · subst o
          rw [ReplaySteps.stamped_counts]
          exact Nat.le_refl _
        · exact Nat.le_of_eq (congrArg Counts.started (ReplaySteps.stamped_counts _ _ _ _ _ o).symm)

end Kernel.CalleeRows
