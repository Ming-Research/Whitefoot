module

public import Whitefoot.ConcurrencyProof.MemberLineage.Context
public import Whitefoot.ConcurrencyProof.MemberLineage.Taken

/-! # The control after a successful row -/

@[expose] public section


namespace Kernel.Lineage

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n u v : Machine P}
  {st t : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff : List Effect}

theorem Executing.counted (r : Executing c env last m n u st f fs ctl)
    (q : Quiet Any st.origin [] u v) (edit : Edit m st t) (counts : Counts)
    (acts : counts.acts = (u.counts f.origin).acts)
    (starts : counts.started = (u.counts f.origin).started)
    (eq : n = commit ((v.setCounts f.origin counts).setStrand t) eff) :
    Advance c env last m n st.id := by
  refine r.turn.counted (eff := eff) (r.quiet.trans q) edit counts ?_ ?_ ?_
  · rw [r.origin, q.count]; exact acts
  · rw [r.origin, q.count]; exact starts
  · rw [r.origin]; exact eq

theorem Executing.exit (b : Option WindowBoundary) {ends : List String} {rel : List (Place × (Owned → List ObjId))} {pt : P}
    (r : Executing c env last m n u st f fs (.scopeExit ends rel pt))
    (run : Yields n (applyControl env u (windowStrand (running st) fs (.scopeExit ends rel pt) b) f fs (.scopeExit ends rel pt) accs eff)) :
    Advance c env last m n st.id := by
  let releases := rel.map fun (p, walk) => (st.reached p, walk)
  let pending := releases.map fun (p, walk) => Pending.release p walk
  have safe : Queue f.origin ((f :: fs).map Frame.act) pending := by
    intro p hp
    obtain ⟨⟨q, walk⟩, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨a, w⟩, ha, eq⟩ := List.mem_map.mp hq
    cases eq
    exact (r.operands.places a (List.mem_map.mpr ⟨_, ha, rfl⟩)).redirect
      r.safe
  let gone := ends.map (Root.binding f.act)
  let w := if gone.isEmpty then u else u.emit st.id [.scopeEnd gone]
  have q : Quiet Any st.origin [] u w := by
    unfold w
    split
    · exact .refl _
    · refine .emit _ _ _ ?_
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      intro root mem
      obtain ⟨name, _, eq⟩ := List.mem_map.mp mem
      exact ⟨f.act, name, eq.symm, .inl (r.stack.head.origin.trans r.origin.symm)⟩
  simp only [applyControl] at run
  split at run
  · exact r.turn.quiet (r.quiet.trans q) ((Edit.go r.turn.ok r.frames pt safe).withWindows
      (windowStrand (running st) fs (.scopeExit ends rel pt) b).windows (r.windowOwners b)) run
  · cases run

theorem Executing.waitHost {fn : HostFn} {args : List Owned} {dest : Place}
    {writes : List Place} {pt : P} (k : Nat)
    (r : Executing c env last m n u st f fs (.host fn args true dest writes pt)) :
    Edit m st { running st with
      mode := .host k dest writes pt none, frames := { f with point := pt } :: fs } := by
  have ok := (r.go pt).sound
  refine ⟨⟨rfl, rfl, fun h => h, fun _ => rfl, rfl⟩, ok.used, ok.windowOwners, ok.result, ok.redirects, ok.within,
    ok.empty, ok.stack, by simp [running], ok.finished,
    ok.pending, ?_, by simp, by simp⟩
  intro _ _ _ _ _ eq
  cases eq
  refine ⟨?_, ?_, by simp, r.waits rfl⟩
  · change Local f.origin dest
    exact r.operands.places _ List.mem_cons_self
  · intro p hp
    change Local f.origin p
    exact r.operands.places _ (List.mem_cons_of_mem _ hp)

/-- The host-call counter advances before submission or immediate
delivery. It leaves both sources of fresh identities unchanged. -/
theorem Executing.hostStep (r : Executing c env last m n u st f fs ctl)
    (q : Quiet Any st.origin [] (u.setCounts f.origin
      { u.counts f.origin with hostCalls := (u.counts f.origin).hostCalls + 1 }) v)
    (edit : Edit m st t) (eq : n = commit (v.setStrand t) eff) :
    Advance c env last m n st.id := by
  subst n
  have pre := r.quiet.store r.turn.state.roots
  have post := q.store pre.1
  refine r.turn.ordinary edit ⟨?_, ?_, by simp⟩ (q.members.trans r.quiet.members)
    ?_ ?_ post.1 (post.2.trans pre.2) (r.quiet.trace.trans q.trace)
  · simp only [commit, Machine.setStrand, q.strands, Machine.setCounts, r.quiet.strands, List.append_nil]
  · rw [edit.same.id]; exact r.turn.present
  · intro x
    change (v.counts x).acts = _
    rw [q.count, countsSet]
    split
    · subst x; simp [r.quiet.count]
    · rw [r.quiet.count]
  · intro x
    change (v.counts x).started = _
    rw [q.count, countsSet]
    split
    · subst x; simp [r.quiet.count]
    · rw [r.quiet.count]

theorem Executing.beginAtomic {obj : ObjId} {h : Atomic} {pt : P}
    (r : Executing c env last m n u st f fs (.atomicBegin obj h pt)) :
    Edit m st { running st with mode := .atomic obj h [] pt } := by
  have edit := Edit.atomic r.turn.ok (r.waits rfl) obj h [] pt (by simp)
  rw [r.pending] at edit
  exact edit

theorem controls (c : C) (env : Env) (openEnd : last.ended = none) : Controls c env last := by
  intro m n u st f fs ctl accs eff b r run
  cases ctl with
  | goto pt => exact r.turn.quiet r.quiet (r.go pt) run
  | call => exact r.call run
  | tail => exact r.tail run
  | ret => exact r.ret b openEnd run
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
      have q := Quiet.createObj (N := Any) (r.target dest List.mem_cons_self) create
      let k := u.counts f.origin
      exact r.counted q (r.go pt) { k with creations := k.creations + 1 } rfl rfl run
    · cases run
  | share obj dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w share
      have q := Quiet.shareObj (N := Any) (r.target dest List.mem_cons_self) share
      exact r.turn.quiet (r.quiet.trans q) (r.go pt) run
    · cases run
  | close handle dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w ps close
      obtain ⟨q, safe⟩ := Quiet.closeObj (N := Any) (stack := (f :: fs).map Frame.act) (r.target handle List.mem_cons_self)
        (r.target dest (List.mem_cons_of_mem _ List.mem_cons_self)) close
      rw [r.origin] at safe
      exact r.turn.quiet (r.quiet.trans q)
        (.go r.turn.ok r.frames pt (safe.append (qs := []) (by simp [Queue]))) run
    · cases run
  | scopeExit => exact r.exit b run
  | atomicBegin obj h pt =>
    simp only [applyControl] at run
    split at run
    · cases run
    · split at run
      · rename_i w begin
        exact r.turn.quiet (r.quiet.trans (.beginAll begin)) r.beginAtomic run
      · cases run
  | atomicEnd pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w ps complete
      obtain ⟨q, safe⟩ := Quiet.complete (N := Any) (stack := (f :: fs).map Frame.act) (o := st.origin) complete
      rw [r.origin] at safe
      exact r.turn.quiet (r.quiet.trans q)
        (.hold r.turn.ok r.frames [] false pt (fun _ => rfl)
          (safe.append (qs := []) (by simp [Queue]))) run
    · cases run
  | host fn args waits dest writes pt =>
    let k := (u.counts f.origin).hostCalls
    cases waits with
    | true =>
      simp only [applyControl, ↓reduceIte] at run
      split at run
      · cases run
      · simp only [Yields] at run
        subst run
        refine r.hostStep (eff := eff ++ [.host]) ?_ ?_ rfl
        · exact .emit _ _ _ (by simp [Kind])
        · exact r.waitHost k
    | false =>
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at run
      split at run
      · cases run
      · rename_i b hw
        split at run
        · rename_i w hd
          have values : env.inputs.hostValues f.origin k writes = true := by
            simpa [Control.receivesValue, k, r.quiet.count] using r.operands.value
          have out := Quiet.write (N := Any) (ids := []) (.inl (r.target dest List.mem_cons_self))
            (outcomeValue values) hd
          have argsWritten := Quiet.hostWrites (N := Any) (st := st)
            (fun p hp => r.target p (List.mem_cons_of_mem _ hp)) values hw
          simp only [Yields] at run
          subst run
          refine r.hostStep (eff := eff ++ [.host]) ?_ ?_ rfl
          · exact .trans (.emit _ _ _ (by simp [Kind])) (argsWritten.trans out)
          · exact r.go pt
        · cases run
  | input dest pt =>
    simp only [applyControl] at run
    split at run
    · rename_i w write
      let k := u.counts f.origin
      have value : (env.inputs.inputValue f.origin k.inputs).targets = none := by
        simpa [Control.receivesValue, k, r.quiet.count] using r.operands.value
      have q := Quiet.write (N := Any) (ids := []) (.inl (r.target dest List.mem_cons_self)) value write
      exact r.counted q (r.go pt) { k with inputs := k.inputs + 1 } rfl rfl run
    · cases run
  | endExecution =>
    simp only [applyControl] at run
    split at run
    · cases run
    · have live := r.turn.notEnded openEnd
      simp only [Yields] at run
      rw [run] at live
      unfold Machine.emit at live
      split at live <;> cases live

end Kernel.Lineage
