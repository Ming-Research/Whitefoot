import Whitefoot.ConcurrencyProof.MemberLineage.Context
import Whitefoot.ConcurrencyProof.MemberLineage.Taken

/-! # The control after a successful row -/

namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u v : Machine P}
  {st t : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff : List Effect}

theorem Executing.counted (r : Executing c env last m n u st f fs ctl)
    (q : Quiet st.origin [] u v) (edit : Edit m st t) (counts : Counts)
    (acts : counts.acts = (u.counts f.origin).acts)
    (starts : counts.started = (u.counts f.origin).started)
    (eq : n = commit ((v.setCounts f.origin counts).setStrand t) eff) :
    Advance c env last m n st.id := by
  refine r.turn.counted (eff := eff) (r.quiet.trans q) edit counts ?_ ?_ ?_
  · rw [r.origin, q.count]; exact acts
  · rw [r.origin, q.count]; exact starts
  · rw [r.origin]; exact eq

theorem Executing.exit {ends : List Root} {rel : List (Place × (Owned → List ObjId))} {pt : P}
    (r : Executing c env last m n u st f fs (.scopeExit ends rel pt))
    (run : Yields n (applyControl env u (running st) f fs (.scopeExit ends rel pt) accs eff)) :
    Advance c env last m n st.id := by
  let releases := rel.map fun (p, walk) => (st.reached p, walk)
  let pending := releases.map fun (p, walk) => Pending.release p walk
  have safe : Queue f.origin pending := by
    intro p hp
    obtain ⟨⟨q, walk⟩, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨a, w⟩, ha, eq⟩ := List.mem_map.mp hq
    cases eq
    exact (r.operands.places a (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha, rfl⟩))).redirect
      r.safe
  let w := if ends.isEmpty then u else u.emit st.id [.scopeEnd ends]
  have q : Quiet st.origin [] u w := by
    unfold w
    split
    · exact .refl _
    · exact .emit _ _ _ (by simp [Kind])
  simp only [applyControl] at run
  split at run
  · exact r.turn.quiet (r.quiet.trans q) (.go r.turn.ok r.frames pt safe) run
  · cases run

theorem Executing.waitHost {dest : Place} {pt : P}
    (r : Executing c env last m n u st f fs (.host dest pt)) :
    Edit m st { running st with mode := .host dest pt } := by
  have ok := r.turn.ok
  refine ⟨⟨rfl, rfl, fun h => h, fun _ => rfl, rfl⟩, ok.used, ok.result, ok.redirects, ok.within,
    ok.empty, ok.stack, ok.running, ok.finished, by simp [running, Queue], ?_, by simp, by simp⟩
  intro d next eq
  cases eq
  change Local st.origin dest
  rw [r.origin]
  exact r.operands.places _ List.mem_cons_self

theorem Executing.beginAtomic {obj : ObjId} {h : Atomic} {pt : P}
    (r : Executing c env last m n u st f fs (.atomicBegin obj h pt)) :
    Edit m st { running st with mode := .atomic obj h [] pt } := by
  have edit := Edit.atomic r.turn.ok (r.waits rfl) obj h [] pt (by simp)
  rw [r.pending] at edit
  exact edit

theorem controls (c : C) (env : Env) (openEnd : last.ended = none) : Controls c env last := by
  intro m n u st f fs ctl accs eff r run
  cases ctl with
  | goto pt => exact r.turn.quiet r.quiet (r.go pt) run
  | call => exact r.call run
  | ret => exact r.ret openEnd run
  | start => exact r.start run
  | overlap => exact r.overlap run
  | join pt =>
    exact r.turn.quiet r.quiet (r.joinMode pt f.children [] (fun _ h => h) (by simp)) run
  | joinOne dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i x found
      have child := List.mem_of_find?_eq_some found
      exact r.turn.quiet r.quiet
        (r.joinMode pt [x] (f.children.filter (· != x)) (by simpa using child)
          (fun _ h => (List.mem_filter.mp h).1)) run
    · cases run
  | create kind walk value dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w create
      have q := Quiet.createObj (r.target dest List.mem_cons_self) create
      let k := u.counts f.origin
      exact r.counted q (r.go pt) { k with creations := k.creations + 1 } rfl rfl run
    · cases run
  | share obj dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w share
      have q := Quiet.shareObj (r.target dest List.mem_cons_self) share
      exact r.turn.quiet (r.quiet.trans q) (r.go pt) run
    · cases run
  | close handle dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w ps close
      obtain ⟨q, safe⟩ := Quiet.closeObj (r.target handle List.mem_cons_self)
        (r.target dest (List.mem_cons_of_mem _ List.mem_cons_self)) close
      rw [r.origin] at safe
      exact r.turn.quiet (r.quiet.trans q)
        (.go r.turn.ok r.frames pt (safe.append (qs := []) (by simp [Queue]))) run
    · cases run
  | scopeExit => exact r.exit run
  | atomicBegin obj h pt =>
    simp only [applyControl] at run
    split at run
    · cases run
    · split at run
      · rename_i w begin
        exact r.turn.quiet (r.quiet.trans (.beginAtomic begin)) r.beginAtomic run
      · cases run
  | atomicEnd pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w ps complete
      obtain ⟨q, safe⟩ := Quiet.complete (o := st.origin) complete
      rw [r.origin] at safe
      exact r.turn.quiet (r.quiet.trans q)
        (.hold r.turn.ok r.frames [] false pt (fun _ => rfl)
          (safe.append (qs := []) (by simp [Queue]))) run
    · cases run
  | host dest pt =>
    simp only [applyControl] at run
    split at run
    · cases run
    · let k := u.counts f.origin
      exact r.counted (.emit u st.id [.hostCall] (by simp [Kind])) r.waitHost
        { k with hostCalls := k.hostCalls + 1 } rfl rfl run
  | hostNow dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w write
      let k := u.counts f.origin
      have value : (env.inputs.hostOutcome f.origin k.hostCalls).targets = none := by
        simpa [Control.receivesValue, k, r.quiet.count] using r.operands.value
      have q := Quiet.write (ids := []) (.inl (r.target dest List.mem_cons_self)) value write
      exact r.counted (.trans (.emit u st.id [.hostNow accs] (by simp [Kind])) q) (r.go pt)
        { k with hostCalls := k.hostCalls + 1 } rfl rfl run
    · cases run
  | input dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w write
      let k := u.counts f.origin
      have value : (env.inputs.inputValue f.origin k.inputs).targets = none := by
        simpa [Control.receivesValue, k, r.quiet.count] using r.operands.value
      have q := Quiet.write (ids := []) (.inl (r.target dest List.mem_cons_self)) value write
      exact r.counted q (r.go pt) { k with inputs := k.inputs + 1 } rfl rfl run
    · cases run
  | endExecution => exact False.elim (endedImpossible (r.turn.notEnded openEnd) run)

end Kernel.Lineage
