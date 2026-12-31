module

public import Whitefoot.SafetyProof.MemberFirst
public import Whitefoot.OwnProofs.HostLands

@[expose] public section


namespace Kernel.MemberEntry

variable {P C : Type} {m : Machine P} {st : Strand P} {f : Frame P} {ctl : Control P}
  {env : Env} {hs : List ObjId} {q : Place} {v : Held} {s : Store}

def Writable (s : Store) (hs : List ObjId) (q : Place) (v : Held) : Prop :=
  s.placeExists q = true ∧ ({ kind := .write, place := q } : Access).admitted hs = true ∧
  FitsWrite s q v

/-- The result is checked in the store left by every argument write. -/
def Destinations (hs : List ObjId) (dest : Place) (out : Held) :
    List (Place × Held) → Store → Prop
  | [], s => Writable s hs dest out
  | (p, w) :: rest, s => Writable s hs p w ∧
      ∀ t, s.put p (some w) = some t → Destinations hs dest out rest t

private theorem writeNext (y : StrandId) (ready : Writable m.store hs q v) :
    ∃ n, lifecycleWrite m y hs q v = .ok n := by
  obtain ⟨live, allowed, fits⟩ := ready
  cases v with
  | owned x =>
    obtain ⟨n, ok, _⟩ := HostLands.write_defined (s := y) (v := x) live allowed fits
    exact ⟨n, ok⟩
  | ref | range =>
    obtain ⟨t, put⟩ := fits.put live
    have hd : ({ kind := .write, place := q } : Access).defined m.store hs = true := by
      simp [Access.defined, live, allowed]
    simp only [lifecycleWrite, hd, put]
    exact ⟨_, rfl⟩

private theorem deliver (y : StrandId) (ps : List (Place × Held))
    (ready : Destinations hs q v ps m.store) :
    ∃ n t, writePairs m y hs ps = .ok n ∧ lifecycleWrite n y hs q v = .ok t := by
  induction ps generalizing m with
  | nil =>
    obtain ⟨t, ok⟩ := writeNext (m := m) y (show Writable m.store hs q v from ready)
    exact ⟨m, t, rfl, ok⟩
  | cons x xs ih =>
    obtain ⟨p, w⟩ := x
    obtain ⟨first, rest⟩ := ready
    obtain ⟨u, ok⟩ := writeNext (m := m) y first
    have put : m.store.put p (some w) = some u.store := by
      simp only [lifecycleWrite] at ok
      split at ok
      · rename_i t _ eq
        cases ok
        rw [Machine.emit_store]
        exact eq
      · cases ok
    obtain ⟨n, t, pairs, last⟩ := ih (m := u) (rest _ put)
    exact ⟨n, t, by rw [writePairs, ok]; exact pairs, last⟩

/-- Local control conditions for the sole frame at birth. Its return
has no caller or result destination. Nested sites run in order. -/
def ControlReady (env : Env) (m : Machine P) (st : Strand P) (f : Frame P) : Control P → Prop
  | .goto _ | .call .. | .overlap .. => True
  | .ret results => f.children = [] ∧ st.resultTo = none ∧
      (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = false ∧
      results.any Owned.releaseWork = false
  | .scopeExit _ rel _ =>
      ∀ x ∈ rel, ({ kind := .consume, place := st.reached x.1 } : Access).admitted st.writes = true
  | .create kind _ value d _ =>
      let o := (f.origin, (m.counts f.origin).creations)
      Writable (m.store.setRoot (kind.root o) (some (.owned value))) st.writes (st.reached d) (.owned (.handle o))
  | .share o d _ => (∃ ob, m.obj? o = some ob ∧ ob.handles ≠ 0) ∧
      Writable m.store st.writes (st.reached d) (.owned (.handle o))
  | .host _ _ false d ps _ =>
      let i := (m.counts f.origin).hostCalls
      Destinations st.writes (st.reached d) (env.inputs.hostOutcome f.origin i)
        ((ps.map st.reached).zip (env.inputs.hostWrites f.origin i)) m.store
  | .input d _ => Writable m.store st.writes (st.reached d)
      (env.inputs.inputValue f.origin (m.counts f.origin).inputs)
  | _ => False

theorem controlNext {accs : List Access} {eff : List Effect}
    (ready : ControlReady env m st f ctl) :
    ∃ n es, applyControl env.solo m st f [] ctl accs eff = .next n es := by
  cases ctl
  case goto | call => exact ⟨_, _, rfl⟩
  case overlap =>
    simp only [applyControl, Env.solo, Env.unordered, Env.inOrder, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  case ret results =>
    obtain ⟨children, dest, held, free⟩ := ready
    simp [applyControl, children, dest, held, free]
    split <;> exact ⟨_, _, rfl⟩
  case scopeExit ends rel next =>
    have allowed : (rel.map fun x => (st.reached x.1, x.2)).all (fun x =>
        ({ kind := .consume, place := x.1 } : Access).admitted st.writes) = true := by
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨a, mem, rfl⟩ := List.mem_map.mp hx
      exact ready a mem
    simp only [applyControl, allowed, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  case create kind walk value d next =>
    let o := (f.origin, (m.counts f.origin).creations)
    let a : Machine P := { m with
      store := m.store.setRoot (kind.root o) (some (.owned value))
      objects := m.objects ++ [(o, { kind, handles := 1 })]
      walks := m.walks ++ [(o, walk)] }
    let b := a.emit st.id [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]
    have there : Writable b.store st.writes (st.reached d) (.owned (.handle o)) := by
      unfold b
      rw [Machine.emit_store]
      exact ready
    obtain ⟨n, ok⟩ := writeNext (m := b) st.id there
    have made : create m st.id st.writes o kind walk value (st.reached d) = .ok n := ok
    simp only [applyControl, show create m st.id st.writes (f.origin, (m.counts f.origin).creations)
      kind walk value (st.reached d) = .ok n from made]
    exact ⟨_, _, rfl⟩
  case share o d next =>
    obtain ⟨⟨ob, found, live⟩, dest⟩ := ready
    let b := (m.setObj o { ob with handles := ob.handles + 1 }).emit st.id [.share o]
    have there : Writable b.store st.writes (st.reached d) (.owned (.handle o)) := by
      unfold b
      rw [Machine.emit_store]
      exact dest
    obtain ⟨n, ok⟩ := writeNext (m := b) st.id there
    have made : share m st.id st.writes o (st.reached d) = .ok n := by
      simp only [share, found, bne_iff_ne]
      rw [ite_eq_left live]
      exact ok
    simp only [applyControl, made]
    exact ⟨_, _, rfl⟩
  case input d next =>
    obtain ⟨n, ok⟩ := writeNext (m := m) (hs := st.writes) (q := st.reached d)
      (v := env.solo.inputs.inputValue f.origin (m.counts f.origin).inputs) st.id ready
    simp only [applyControl, ok]
    exact ⟨_, _, rfl⟩
  case host fn args waits d ps next =>
    cases waits
    · let o := f.origin
      let i := (m.counts o).hostCalls
      let a := m.setCounts o { m.counts o with hostCalls := i + 1 }
      let ws := (ps.map st.reached).zip (env.solo.inputs.hostWrites o i)
      let out := env.solo.inputs.hostOutcome o i
      let b := a.emit st.id [.hostNow fn args i out (ws.map Prod.snd) accs]
      have there : Destinations st.writes (st.reached d) out ws b.store := by
        unfold b
        rw [Machine.emit_store]
        exact ready
      obtain ⟨n, t, pairs, last⟩ := deliver (m := b) st.id ws there
      simp only [applyControl, Bool.false_eq_true, ↓reduceIte]
      unfold b a ws out i o at pairs
      unfold out i o at last
      rw [pairs]
      simp only [last]
      exact ⟨_, _, rfl⟩
    · cases ready
  all_goals cases ready

end Kernel.MemberEntry
