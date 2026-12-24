import Whitefoot.ConcurrencyProof.FrameSample
import Whitefoot.ConcurrencyProof.ReplayEffects
import Whitefoot.ConcurrencyProof.StepCounts

/-!
# The frame of reads at the class of rows: block F1 of part L12's proofs (#824)

`frameRepeatsRows` proves `FrameRepeatsRows`: a step of the class of rows is
taken alike from every machine that agrees on what it reads. The class holds
the row that goes on, calls, makes a tail transfer, returns, makes a host
call, takes an input or ends the execution; the resume of a strand at a host
call; and the host's production of an outcome and its termination
(`sourceClass`, `ConcurrencyLemmas.lean`).

Each step is built at both machines side by side (`FrameSample.Pair`), from
the shared lemmas of `FrameReads.lean`. `controlAlike` follows the control of
a row, one case for each way it ends; `resumeRepeats`, `produceRepeats` and
`terminateRepeats` are the steps that execute no row. A step is in turn at
the second machine because the host's termination has come at none of the
places its host effects take (`turnAlike`), as many as its host events
(`StepCounts.lean`).

It takes no premise. The plan of part L12's proofs is
`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7.
-/

namespace Kernel
namespace FrameSample.Pair

open FrameStep FrameReads StorePut

variable {C P : Type} {m n m' a b : Machine P} {s y : StrandId}
  {Z : Place → Prop} {A : ActId → Prop} {T : StrandId → Prop} {o : StrandId} {ks : List EvKind}

/-! ## More operations on two steps side by side -/

/-- Events alike but for the order of the roots a scope's end names. -/
theorem emitAlike (h : Pair Z A T o a b ks m n) (hy : T y) {new new' : List EvKind} (same : KindsAlike new new') :
    Pair Z A T o a b (ks ++ new) (m.emit y new) (n.emit y new') :=
  ⟨h.agree.emit y same, h.preL.trans (emit_grows h.agree.recordL y new),
    h.preR.trans (emit_grows h.agree.recordR y new'),
    stepEvents_alike h.preL h.preR h.agree.recordL h.agree.recordR h.events same (h.agree.origin hy), by
    rw [stepEvents_emit h.preL h.agree.recordL, List.map_append, h.kinds, emitted_kinds]⟩

/-- The writes of places in order. -/
theorem writes (h : Pair Z A T o a b ks m n) (hy : T y) {hs : List ObjId} {ps : List (Place × Held)}
    (hp : ∀ x ∈ ps, Z x.1) (ok : writePairs m y hs ps = .ok m') :
    ∃ n', writePairs n y hs ps = .ok n' ∧
      Pair Z A T o a b (ks ++ ps.flatMap fun x => written x.1 x.2) m' n' ∧
      m'.strands = m.strands ∧ m'.members = m.members ∧ n'.members = n.members := by
  obtain ⟨t, u, rfl, right, ta, ua, keep⟩ := FrameReads.writesAlike ps (fun x hx => h.agree.places x.1 (hp x hx)) ok
  exact ⟨_, right, (h.silent (h.agree.stores ta ua keep) rfl rfl).emit hy _, Machine.emit_strands _ _ _,
    emit_members _ _ _, emit_members _ _ _⟩

theorem drop (h : Pair Z A T o a b ks m n) (act : ActId) :
    Pair Z A T o a b ks (m.dropActivation act) (n.dropActivation act) :=
  h.silent (h.agree.drop act) rfl rfl

theorem setCounts (h : Pair Z A T o a b ks m n) (k : Counts) :
    Pair Z A T o a b ks (m.setCounts o k) (n.setCounts o k) :=
  h.silent (h.agree.setCounts k) rfl rfl

/-- The execution ends with one status. -/
theorem ends (h : Pair Z A T o a b ks m n) (v : Held) :
    Pair Z A T o a b ks { m with ended := some v } { n with ended := some v } :=
  h.silent ⟨h.agree.recordL, h.agree.recordR, rfl, h.agree.counts, h.agree.strands, h.agree.places, fun act ha =>
    ⟨(h.agree.acts act ha).live, (h.agree.acts act ha).roots, (h.agree.acts act ha).ended⟩⟩ rfl rfl

theorem alike_mark {l l' : List Event} (h : EventsAlike l l') :
    EventsAlike (l.map fun e => { e with byHost := true }) (l'.map fun e => { e with byHost := true }) := by
  have key : ∀ e : Event, Event.key { e with byHost := true } = { Event.key e with byHost := true } := by
    rintro ⟨x, k, z, w⟩
    cases k <;> rfl
  have keys : ∀ l : List Event, (l.map fun e => ({ e with byHost := true } : Event)).map Event.key =
      (l.map Event.key).map fun e => { e with byHost := true } := by
    intro l
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun e _ => key e
  have roots : ∀ l : List Event, (l.map fun e => ({ e with byHost := true } : Event)).map Event.scopeRoots =
      l.map Event.scopeRoots := by
    intro l
    rw [List.map_map]
    exact List.map_congr_left fun e _ => rfl
  refine ⟨by rw [keys, keys, h.1], fun i r => ?_⟩
  rw [roots, roots]
  exact h.2 i r

/-- The events of a step of the host, marked as its own. -/
theorem mark (h : Pair Z A T o a b ks m n) :
    Pair Z A T o a b ks (m.markHost a.trace.size) (n.markHost b.trace.size) := by
  obtain ⟨es, el⟩ := h.preL
  obtain ⟨es', er⟩ := h.preR
  refine ⟨⟨h.agree.recordL, h.agree.recordR, h.agree.ended, h.agree.counts, h.agree.strands, h.agree.places,
    fun act ha => ⟨(h.agree.acts act ha).live, (h.agree.acts act ha).roots, (h.agree.acts act ha).ended⟩⟩,
    ⟨_, (Machine.markHost_append el.symm).symm⟩, ⟨_, (Machine.markHost_append er.symm).symm⟩, ?_, ?_⟩
  · rw [stepEvents_mark h.preL, stepEvents_mark h.preR]
    exact alike_mark h.events
  · rw [stepEvents_mark h.preL, List.map_map, ← h.kinds]
    exact List.map_congr_left fun e _ => rfl

/-- A last return: an activation a tail transfer began ends. -/
theorem lastReturn (h : Pair Z A T o a b ks m n) (hy : T y) {act : ActId} (ha : A act)
    (um : (m.store.roots.map (·.1)).Nodup) (un : (n.store.roots.map (·.1)).Nodup) :
    ∃ new, Pair Z A T o a b (ks ++ new) (m.lastReturn y act) (n.lastReturn y act) ∧ ∀ k ∈ new, Plain k := by
  by_cases first : act = (y, 0)
  · rw [Machine.lastReturn_first first, Machine.lastReturn_first first]
    exact ⟨[], by rw [List.append_nil]; exact h, fun k hk => absurd hk List.not_mem_nil⟩
  · rw [Machine.lastReturn_replaced first, Machine.lastReturn_replaced first]
    refine ⟨activationEnd m act,
      (h.emitAlike hy (activationEnd_alike (h.agree.acts act ha) um un)).drop act, fun k hk => ?_⟩
    obtain ⟨_, rfl⟩ := activationEnd_scope hk
    exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

end FrameSample.Pair

namespace FrameRows

open FrameStep FrameReads FrameSample StorePut

variable {C P : Type} {m n m' m₁ a b : Machine P} {s y : StrandId}

/-! ## The accesses a step's events name -/

theorem reads_refl (t : Store) (q : Place) : Reads t t q := ⟨⟨rfl, Iff.rfl⟩, rfl⟩

/-- The kinds of the events a step appends are among its events. -/
theorem kind_emit (pre : a.trace.toList <+: m.trace.toList) (hr : m.record = true) {ks : List EvKind}
    {k : EvKind} (h : k ∈ ks) : k ∈ (stepEvents a (m.emit y ks)).map (·.kind) := by
  rw [stepEvents_emit pre hr, List.map_append, emitted_kinds]
  exact List.mem_append_right _ h

/-- So are those it made before. -/
theorem kind_keep (pre : a.trace.toList <+: m.trace.toList) (hr : m.record = true) {ks : List EvKind}
    {k : EvKind} (h : k ∈ (stepEvents a m).map (·.kind)) :
    k ∈ (stepEvents a (m.emit y ks)).map (·.kind) := by
  rw [stepEvents_emit pre hr, List.map_append]
  exact List.mem_append_left _ h

/-- A lifecycle write names its place. -/
theorem write_named (pre : a.trace.toList <+: m.trace.toList) (hr : m.record = true) {hs : List ObjId}
    {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok m') :
    EvKind.access { kind := .write, place := p } ∈ (stepEvents a m').map (·.kind) := by
  obtain ⟨t, _, rfl, _⟩ := writeAlike (n := m) (reads_refl _ _) ok
  exact kind_emit (m := { m with store := t }) pre hr (access_mem_ofWrite _ _ _)

theorem write_keep (pre : a.trace.toList <+: m.trace.toList) (hr : m.record = true) {hs : List ObjId}
    {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok m') {k : EvKind}
    (h : k ∈ (stepEvents a m).map (·.kind)) : k ∈ (stepEvents a m').map (·.kind) := by
  obtain ⟨t, _, rfl, _⟩ := writeAlike (n := m) (reads_refl _ _) ok
  exact kind_keep (m := { m with store := t }) pre hr h

/-- So do several. -/
theorem writes_named (pre : a.trace.toList <+: m.trace.toList) (hr : m.record = true) {hs : List ObjId}
    {ps : List (Place × Held)} (ok : writePairs m y hs ps = .ok m') {x : Place × Held} (hx : x ∈ ps) :
    EvKind.access { kind := .write, place := x.1 } ∈ (stepEvents a m').map (·.kind) := by
  obtain ⟨t, _, rfl, _⟩ := FrameReads.writesAlike (n := m) ps (fun _ _ => reads_refl _ _) ok
  exact kind_emit (m := { m with store := t }) pre hr
    (List.mem_flatMap.mpr ⟨x, hx, access_mem_ofWrite _ _ _⟩)

theorem writes_grow (pre : a.trace.toList <+: m.trace.toList) (hr : m.record = true) {hs : List ObjId}
    {ps : List (Place × Held)} (ok : writePairs m y hs ps = .ok m') : a.trace.toList <+: m'.trace.toList := by
  obtain ⟨t, _, rfl, _⟩ := FrameReads.writesAlike (n := m) ps (fun _ _ => reads_refl _ _) ok
  exact pre.trans (emit_grows (m := { m with store := t }) hr _ _)

theorem writes_record (hr : m.record = true) {hs : List ObjId} {ps : List (Place × Held)}
    (ok : writePairs m y hs ps = .ok m') : m'.record = true := by
  obtain ⟨t, _, rfl, _⟩ := FrameReads.writesAlike (n := m) ps (fun _ _ => reads_refl _ _) ok
  rw [emit_eq _ _ _ (show ({ m with store := t } : Machine P).record = true from hr)]
  exact hr

theorem written_plain {p : Place} {v : Held} {k : EvKind} (h : k ∈ written p v) : Plain k := row_plain h

theorem writes_plain {ps : List (Place × Held)} {k : EvKind}
    (h : k ∈ ps.flatMap fun x => written x.1 x.2) : Plain k := by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
  exact written_plain h

theorem here_of (e : m'.strands = m.strands) (here : (m.strand? y).isSome = true) :
    (m'.strand? y).isSome = true := by
  unfold Machine.strand? at here ⊢
  rw [e]
  exact here

/-! ## What a return leaves in its activation -/

/-- Two machines that agree on an activation find the same of the values its
bindings hold. -/
theorem heldAlike {act : ActId} (h : SameAct m n act) (um : (m.store.roots.map (·.1)).Nodup)
    (un : (n.store.roots.map (·.1)).Nodup) (copies : List Place) (q : Held → Bool) :
    (m.store.held act copies).any q = (n.store.held act copies).any q := by
  have one : ∀ {m n : Machine P}, SameAct m n act → (m.store.roots.map (·.1)).Nodup →
      (m.store.held act copies).any q = true → (n.store.held act copies).any q = true := by
    intro m n h um some
    obtain ⟨v, hv, qv⟩ := List.any_eq_true.mp some
    refine List.any_eq_true.mpr ⟨v, ?_, qv⟩
    unfold Store.held at hv ⊢
    obtain ⟨⟨r, x⟩, mem, eq⟩ := List.mem_filterMap.mp hv
    refine List.mem_filterMap.mpr ⟨(r, x), ?_, eq⟩
    cases r with
    | binding z name =>
      have hz : z = act := by
        dsimp only at eq
        split at eq
        · rename_i c
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp c).1
        · cases eq
      subst hz
      exact StrandLocal.mem_of_root? ((h.roots name).symm.trans (Store.root?_of_mem um mem))
    | _ => simp at eq
  exact Bool.eq_iff_iff.mpr ⟨one h um,
    one ⟨h.live.symm, fun x => (h.roots x).symm, fun x => (h.ended x).symm⟩ un⟩

/-! ## The control of a row -/

theorem plain_nil : ∀ k ∈ ([] : List EvKind), Plain k := fun _ h => absurd h List.not_mem_nil

theorem plain_append {ks ks' : List EvKind} (h : ∀ k ∈ ks, Plain k) (h' : ∀ k ∈ ks', Plain k) :
    ∀ k ∈ ks ++ ks', Plain k := fun k hk => (List.mem_append.mp hk).elim (h k) (h' k)

theorem begun_mem (m : Machine P) (act : ActId) (args : List (String × Held)) (y : StrandId) (ks : List EvKind) :
    act ∈ (({ m with store := bindArgs m.store act args } : Machine P).emit y ks).store.acts := by
  rw [emit_store]
  show act ∈ (bindArgs m.store act args).acts
  rw [(bindArgs_roots _ _ _).1]
  exact List.mem_cons_self

theorem lastReturn_members (m : Machine P) (y : StrandId) (act : ActId) :
    (m.lastReturn y act).members = m.members := by
  rcases Machine.lastReturn_cases m y act with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  exact emit_members _ _ _

/-- An `if` that gives `z` gives it by one of its branches. -/
theorem of_ite {α : Sort _} {p : Prop} [Decidable p] {x y z : α} (h : (if p then x else y) = z) :
    (p ∧ x = z) ∨ (¬p ∧ y = z) := by
  by_cases c : p
  · exact .inl ⟨c, (ite_eq_left c).symm.trans h⟩
  · exact .inr ⟨c, (ite_eq_right c).symm.trans h⟩

section Control

variable {Z : Place → Prop} {A : ActId → Prop} {ks : List EvKind} {env : Env} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {accs : List Access} {eff e : List Effect}

/-- What the control `ctl` does at `n`, beside what it did at `m`: the same
step, built side by side, with events that create nothing and start
nothing. -/
def Alike (Z : Place → Prop) (A : ActId → Prop) (a b : Machine P) (ks : List EvKind) (env : Env)
    (n : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (ctl : Control P)
    (accs : List Access) (eff : List Effect) (m m₁ : Machine P) (e : List Effect) : Prop :=
  ∃ new n₁, applyControl env n st f callers ctl accs eff = .next n₁ e ∧
    Pair Z A (· = st.id) f.origin a b (ks ++ new) m₁ n₁ ∧
    m₁.members = m.members ∧ n₁.members = n.members ∧ ∀ k ∈ new, Plain k

/-- A return. -/
theorem retAlike {results : List Owned} (h : Pair Z A (· = st.id) f.origin a b ks m n)
    (here : (m.strand? st.id).isSome = true) (um : (m.store.roots.map (·.1)).Nodup)
    (un : (n.store.roots.map (·.1)).Nodup) (ha : A f.act)
    (ok : applyControl env m st f callers (.ret results) accs eff = .next m₁ e)
    (places : ∀ x, EvKind.access x ∈ (stepEvents a m₁).map (·.kind) → Z x.place) :
    Alike Z A a b ks env n st f callers (.ret results) accs eff m m₁ e := by
  have sa := h.agree.acts _ ha
  have held := heldAlike sa um un
  have ending : ∀ v : Held, applyControl env n st f callers (.ret results) accs eff =
        .next (({ n with ended := some v } : Machine P).emit st.id [.ended]) e →
      Alike Z A a b ks env n st f callers (.ret results) accs eff m
        (({ m with ended := some v } : Machine P).emit st.id [.ended]) e := by
    intro v c
    refine ⟨[.ended], _, c, (h.ends v).emit rfl _, emit_members _ _ _, emit_members _ _ _, fun k hk => ?_⟩
    rw [List.mem_singleton.mp hk]
    exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  cases callers with
  | nil =>
    simp only [applyControl] at ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨c0, ok⟩
    · cases ok
    rcases of_ite ok with ⟨c1, ok⟩ | ⟨c1, ok⟩
    · cases ok
      exact ending _ (by
        simp only [applyControl]
        rw [ite_eq_right c0, ite_eq_left c1])
    rcases of_ite ok with ⟨_, ok⟩ | ⟨c2, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨c3, ok⟩
    · cases ok
    rcases of_ite ok with ⟨c4, ok⟩ | ⟨c4, ok⟩
    · rcases of_ite ok with ⟨_, ok⟩ | ⟨c5, ok⟩
      · cases ok
      rcases of_ite ok with ⟨c6, ok⟩ | ⟨_, ok⟩
      · split at ok
        · rename_i walk rt rr
          split at ok
          · rename_i m₂ w
            cases ok
            have named := write_named h.preL h.agree.recordL w
            obtain ⟨n₂, okn, q, str, ml, mr⟩ := h.write (p := discardedResultPlace f.act) rfl
              (places { kind := .write, place := discardedResultPlace f.act } named) w
            have q := q.setStrand { st with
                frames := []
                resultRelease := none
                pending := [.release (discardedResultPlace f.act) walk, .drop f.act] } rfl (here_of str here)
            refine ⟨_, _, ?_, q, ml, mr, fun k hk => written_plain hk⟩
            simp only [applyControl]
            rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ← held, ite_eq_right c3, ite_eq_left c4,
              ite_eq_right c5, ite_eq_left c6]
            simp only [rt, rr, okn]
          · cases ok
        · cases ok
      · cases ok
    · cases ok
      obtain ⟨new, q, plain⟩ := h.lastReturn (y := st.id) rfl ha um un
      have q := q.setStrand { st with
          completed := true
          frames := []
          result := if (!(if (([] : List (Frame P)).isEmpty) = true then st.resultTo.toList
              else f.dests).isEmpty) = true
            then results.head?.map Held.owned else none } rfl
          (here_of (Machine.lastReturn_strands _ _ _) here)
      refine ⟨new, _, ?_, q, lastReturn_members _ _ _, lastReturn_members _ _ _, plain⟩
      simp only [applyControl]
      rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ← held, ite_eq_right c3, ite_eq_right c4]
  | cons g rest =>
    simp only [applyControl] at ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨c0, ok⟩
    · cases ok
    rcases of_ite ok with ⟨c1, ok⟩ | ⟨c1, ok⟩
    · cases ok
      exact ending _ (by
        simp only [applyControl]
        rw [ite_eq_right c0, ite_eq_left c1])
    rcases of_ite ok with ⟨_, ok⟩ | ⟨c2, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨c3, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨c4, ok⟩
    · cases ok
    generalize w : writePairs ((m.emit st.id (activationEnd m f.act)).dropActivation f.act) st.id st.writes _ = made
      at ok
    cases made with
    | error why => cases ok
    | ok m₂ =>
      cases ok
      have p := (h.emitAlike (y := st.id) rfl (activationEnd_alike sa um un)).drop f.act
      have named := fun (x : Place × Held) hx => writes_named p.preL p.agree.recordL w (x := x) hx
      obtain ⟨n₂, okn, q, str, ml, mr⟩ := p.writes rfl
        (fun x hx => places { kind := .write, place := x.1 } (named x hx)) w
      have q := q.setStrand { st with frames := g :: rest } rfl
        (here_of (str.trans (Machine.emit_strands _ _ _)) here)
      rw [List.append_assoc] at q
      refine ⟨_, _, ?_, q, ml.trans (emit_members _ _ _), mr.trans (emit_members _ _ _),
        plain_append (fun k hk => ?_) fun k hk => writes_plain hk⟩
      · simp only [applyControl]
        rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ← held, ite_eq_right c3, ite_eq_right c4, okn]
      · obtain ⟨_, rfl⟩ := activationEnd_scope hk
        exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- A host call: one that waits, or one that completes in its own step. -/
theorem hostAlike {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : P}
    (h : Pair Z A (· = st.id) f.origin a b ks m n) (here : (m.strand? st.id).isSome = true)
    (ok : applyControl env m st f callers (.host fn args waits dest writes next) accs eff = .next m₁ e)
    (places : ∀ x, EvKind.access x ∈ (stepEvents a m₁).map (·.kind) → Z x.place) :
    Alike Z A a b ks env n st f callers (.host fn args waits dest writes next) accs eff m m₁ e := by
  have same := h.agree.counts
  have g := h.setCounts { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 }
  simp only [applyControl] at ok
  split at ok
  · rename_i cw
    split at ok
    · cases ok
    rename_i cm
    cases ok
    refine ⟨[.hostCall fn args (m.counts f.origin).hostCalls], _, ?_,
      (g.emit (y := st.id) rfl _).setStrand { st with
        frames := { f with point := next } :: callers
        mode := .host (m.counts f.origin).hostCalls dest writes next none } rfl
        (here_of (Machine.emit_strands _ _ _) here), emit_members _ _ _, emit_members _ _ _, fun k hk => ?_⟩
    · simp only [applyControl]
      rw [← same, ite_eq_left cw, ite_eq_right cm]
    · rw [List.mem_singleton.mp hk]
      exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  · rename_i cw
    split at ok
    · cases ok
    rename_i m₂ w
    split at ok
    · rename_i m₃ wd
      cases ok
      have p := g.emit (y := st.id) rfl [.hostNow fn args (m.counts f.origin).hostCalls
        (env.inputs.hostOutcome f.origin (m.counts f.origin).hostCalls)
        (((writes.map st.reached).zip
          (env.inputs.hostWrites f.origin (m.counts f.origin).hostCalls)).map Prod.snd) accs]
      have pre := writes_grow p.preL p.agree.recordL w
      have named := fun (x : Place × Held) hx => write_keep pre (writes_record p.agree.recordL w) wd
        (writes_named p.preL p.agree.recordL w (x := x) hx)
      obtain ⟨n₂, okn, q, str, ml, mr⟩ := p.writes rfl
        (fun x hx => places { kind := .write, place := x.1 } (named x hx)) w
      have last := write_named q.preL q.agree.recordL wd
      obtain ⟨n₃, okd, r, str', ml', mr'⟩ := q.write (p := st.reached dest) rfl
        (places { kind := .write, place := st.reached dest } last) wd
      have r := r.setStrand { st with frames := { f with point := next } :: callers } rfl
        (here_of (str'.trans (str.trans (Machine.emit_strands _ _ _))) here)
      rw [List.append_assoc, List.append_assoc] at r
      refine ⟨_, _, ?_, r, ml'.trans (ml.trans (emit_members _ _ _)), mr'.trans (mr.trans (emit_members _ _ _)),
        plain_append (fun k hk => ?_) (plain_append (fun k hk => writes_plain hk) fun k hk => written_plain hk)⟩
      · simp only [applyControl]
        rw [← same, ite_eq_right cw]
        simp only [okn, okd]
      · rw [List.mem_singleton.mp hk]
        exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
    · cases ok

/-- The control of a row of the class of rows is carried out alike at two
machines that agree at the places the step's events name, on the activations
it begins, and, where it returns, on the one it leaves. -/
theorem controlAlike {ctl : Control P} (h : Pair Z A (· = st.id) f.origin a b ks m n)
    (here : (m.strand? st.id).isSome = true) (um : (m.store.roots.map (·.1)).Nodup)
    (un : (n.store.roots.map (·.1)).Nodup) (rows : ctl.stepClass = .rows)
    (ok : applyControl env m st f callers ctl accs eff = .next m₁ e)
    (places : ∀ x, EvKind.access x ∈ (stepEvents a m₁).map (·.kind) → Z x.place)
    (begins : ∀ act, act ∉ m.store.acts → act ∈ m₁.store.acts → A act)
    (fresh : (f.origin, (m.counts f.origin).acts) ∉ m.store.acts)
    (leaves : ∀ results, ctl = .ret results → A f.act) :
    Alike Z A a b ks env n st f callers ctl accs eff m m₁ e := by
  have same := h.agree.counts
  cases ctl with
  | goto next =>
    simp only [applyControl] at ok
    cases ok
    exact ⟨[], _, rfl, by
      rw [List.append_nil]
      exact h.setStrand { st with frames := { f with point := next } :: callers } rfl here, rfl, rfl, plain_nil⟩
  | call entry args dests resume =>
    obtain ⟨rfl, rfl⟩ := StrandStep.next.inj (show StrandStep.next (FrameSample.called m st f callers
      (m.counts f.origin) entry args dests resume) eff = .next m₁ e from ok)
    refine ⟨_, FrameSample.called n st f callers (m.counts f.origin) entry args dests resume, ?_,
      h.called here (begins _ fresh called_mem), emit_members _ _ _, emit_members _ _ _, fun k hk => bind_plain hk⟩
    rw [same]
    rfl
  | ret results => exact retAlike h here um un (leaves results rfl) ok places
  | tail entry args rel =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    rename_i c0
    split at ok
    · cases ok
    rename_i c1
    cases ok
    have p := ((h.silent (bind_agree h.agree (begins _ fresh (begun_mem m _ args st.id
      (bindEvents (f.origin, (m.counts f.origin).acts) args))) args) rfl rfl).emit (y := st.id) rfl
      (bindEvents (f.origin, (m.counts f.origin).acts) args)).setCounts
      { m.counts f.origin with acts := (m.counts f.origin).acts + 1 }
    have q := p.setStrand { st with
        frames := { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests,
                    origin := f.origin } :: callers
        pending := st.pending ++ (rel.map fun (p, w) => (st.reached p, w)).map (fun (p, w) => Pending.release p w) ++
          [Pending.drop f.act] } rfl (here_of (Machine.emit_strands _ _ _) here)
    refine ⟨_, _, ?_, q, emit_members _ _ _, emit_members _ _ _, fun k hk => bind_plain hk⟩
    simp only [applyControl]
    rw [ite_eq_right c0, ite_eq_right c1, ← same]
  | host fn args waits dest writes next => exact hostAlike h here ok places
  | input dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i m₂ w
      cases ok
      have named := write_named h.preL h.agree.recordL w
      obtain ⟨n₂, okn, q, str, ml, mr⟩ := h.write (p := st.reached dest) rfl
        (places { kind := .write, place := st.reached dest } named) w
      have q := (q.setCounts { m.counts f.origin with inputs := (m.counts f.origin).inputs + 1 }).setStrand
        { st with frames := { f with point := next } :: callers } rfl (here_of str here)
      refine ⟨_, _, ?_, q, ml, mr, fun k hk => written_plain hk⟩
      simp only [applyControl]
      rw [← same]
      simp only [okn]
    · cases ok
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    rename_i cm
    cases ok
    refine ⟨[.hostCall fn args (m.counts f.origin).hostCalls, .ended], _, ?_,
      ((h.ends status).emit (y := st.id) rfl _).setCounts
        { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 },
      emit_members _ _ _, emit_members _ _ _, fun k hk => ?_⟩
    · simp only [applyControl]
      rw [← same, ite_eq_right cm]
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
      · rw [List.mem_singleton.mp hk]
        exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  | _ => simp [Control.stepClass] at rows

/-- A return leaves the strand without the activation it ran, or ends the
execution. -/
theorem ret_leaves {results : List Owned} (here : (m.strand? st.id).isSome = true)
    (ok : applyControl env m st f callers (.ret results) accs eff = .next m₁ e) :
    (m₁.ended.isNone && m₁.store.acts.contains f.act &&
      match m₁.strand? st.id with
      | some st' => st'.frames.any (·.act == f.act)
      | none => false) = false := by
  have empty : ∀ {u : Machine P} {x : Strand P}, u.strands = m.strands → x.id = st.id → x.frames = [] →
      ((u.setStrand x).ended.isNone && (u.setStrand x).store.acts.contains f.act &&
        match (u.setStrand x).strand? st.id with
        | some st' => st'.frames.any (·.act == f.act)
        | none => false) = false := by
    intro u x str hx none
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (here_of str here)
    rw [strand?_setStrand_self u hx hz]
    simp [none]
  have over : ∀ v : Held, ((({ m with ended := some v } : Machine P).emit st.id [.ended]).ended.isNone) = false := by
    intro v
    unfold Machine.emit
    split <;> rfl
  cases callers with
  | nil =>
    simp only [applyControl] at ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
      simp only [over, Bool.false_and]
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
      · cases ok
      rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
      · split at ok
        · split at ok
          · rename_i w
            cases ok
            exact empty (lifecycleWrite_strands w) rfl rfl
          · cases ok
        · cases ok
      · cases ok
    · cases ok
      exact empty (Machine.lastReturn_strands _ _ _) rfl rfl
  | cons g rest =>
    simp only [applyControl] at ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
      simp only [over, Bool.false_and]
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
    rcases of_ite ok with ⟨_, ok⟩ | ⟨_, ok⟩
    · cases ok
    generalize w : writePairs ((m.emit st.id (activationEnd m f.act)).dropActivation f.act) st.id st.writes _ = made
      at ok
    cases made with
    | error why => cases ok
    | ok m₂ =>
      cases ok
      have acts := (ReplayEffects.writePairs_moves w).1
      have gone : m₂.store.acts.contains f.act = false := by
        apply Bool.eq_false_iff.mpr
        intro c
        rw [acts] at c
        exact (mem_drop.mp (List.contains_iff_mem.mp c)).2 rfl
      show (m₂.ended.isNone && m₂.store.acts.contains f.act && _) = false
      rw [gone, Bool.and_false, Bool.false_and]

end Control

/-! ## A strand's step -/

section Step

variable [Code C P] {c : C} {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {e : List Effect}

/-- A step's host events are as many as the places of the order of host
effects it takes. -/
theorem hostCount {y : StrandId} (t : StepCounts.Tally y m m₁ e) :
    ((stepEvents m (commit m₁ e)).filter Event.host).length = e.count .host := by
  obtain ⟨new, tr, same, _⟩ := t.events
  have host : new.countP Event.host = e.count .host := by
    have own := t.own
    rw [← same] at own ⊢
    exact StepCounts.events_count own (x := .host) (by simp)
  have ev : stepEvents m (commit m₁ e) = new := by
    show m₁.trace.toList.drop m.trace.size = new
    rw [tr, ← Array.length_toList, List.drop_left]
  rw [ev, ← List.countP_eq_length_filter, host]

theorem afterRow_store (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) :
    (afterRow m y t evs).store = t := by
  unfold afterRow
  rw [Machine.noteClaims_store, emit_store]

/-- A running strand that owes nothing executes its row. -/
theorem stepRun (going : m.ended = none) (hs : m.strand? st.id = some st) (active : st.completed = false)
    (owes : st.pending = []) (mode : st.mode = .run) :
    stepStrand c env.unordered m st.id = rowStep c env.unordered m { st with steps := st.steps + 1 } := by
  cases st
  dsimp only at hs active owes mode
  subst active owes mode
  unfold stepStrand
  simp only [going, hs, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]

/-- A row of the class of rows, with its control. -/
theorem rowRepeats {t : Store} {evs : List RowEvent} {ctl : Control P}
    (rm : Reaches c env.unordered (Machine.start c) m) (rn : Reaches c env.unordered (Machine.start c) n)
    (hs : m.strand? st.id = some st) (active : st.completed = false) (going : m.ended = none)
    (owes : st.pending = []) (mode : st.mode = .run) (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl)
    (rows : ctl.stepClass = .rows)
    (hn : applyControl env.unordered (afterRow m st.id t evs) { st with steps := st.steps + 1 } f callers ctl
      (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m₁ e)
    (turn : stepInTurn env.unordered n st.id e = true)
    (ag : ReadsAgree env.unordered m n (commit m₁ e) st.id) :
    Repeats c env m (commit m₁ e) n (.strand st.id) := by
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  have ho := originOf_top hs top
  have here : ((afterRow m st.id t evs).strand? st.id).isSome = true := by
    rw [afterRow_strand, hs]
    rfl
  obtain ⟨_, _, left⟩ := (Pair.self im.record (· = st.id) f.origin).row (y := st.id) rfl row fun _ _ => trivial
  obtain ⟨_, _, tally⟩ := StepCounts.controls left.agree.recordL hn
  obtain ⟨more, tr, _⟩ := tally.events
  have kinds : (stepEvents m (commit m₁ e)).map (·.kind) =
      evs.map RowEvent.toEvKind ++ more.map (·.kind) := by
    have ev : stepEvents m (commit m₁ e) = stepEvents m (afterRow m st.id t evs) ++ more :=
      stepEvents_extend (n := commit m₁ e) left.preL tr
    rw [ev, List.map_append, left.kinds]
  have p := Pair.start im inn ag
  rw [ho] at p
  obtain ⟨u, run', p⟩ := p.row (y := st.id) rfl row fun x hx =>
    named_of kinds (List.mem_append_left _ (access_kind hx))
  have acts : (afterRow m st.id t evs).store.acts = m.store.acts := by
    rw [afterRow_store]
    exact (execRow_frame _ _ _ _ _ _ row im.bound).2.1
  have um : ((afterRow m st.id t evs).store.roots.map (·.1)).Nodup := by
    rw [afterRow_store]
    exact (Reachability.Clean.row _ ⟨roots_nodup rm, activationIds_nodup rm⟩ row).1
  have un : ((afterRow n st.id u evs).store.roots.map (·.1)).Nodup := by
    rw [afterRow_store]
    exact (Reachability.Clean.row _ ⟨roots_nodup rn, activationIds_nodup rn⟩ run').1
  obtain ⟨new, n₁, cn, q, ml, mr, plain⟩ := controlAlike (st := { st with steps := st.steps + 1 }) p here um un
    rows hn (fun x hx => named_of (m' := commit m₁ e) rfl hx)
    (fun act no yes => born (m' := commit m₁ e) (by rw [← acts]; exact no) yes)
    (by
      rw [acts, afterRow_counts]
      exact (FrameStep.Rel.refl (s := st.id) im).freshCall f.origin)
    (fun results eq => by
      subst eq
      have gone := ret_leaves (st := { st with steps := st.steps + 1 }) here hn
      unfold Machine.stepActs
      refine List.mem_append_right _ ?_
      simp only [hs, owes, mode, top]
      have out : ∀ x : Bool, x = false → f.act ∈ (if x = true then [] else [f.act]) := by
        rintro _ rfl
        exact List.mem_singleton.mpr rfl
      exact out _ gone)
  refine Pair.repeats (s := st.id) (added := []) q rfl ho
    (stepAt_of ((stepRow (ag.ended.trans going) (ag.strand.trans hs) active owes mode top run').trans cn) turn)
    ((ml.trans (afterRow_members _ _ _ _)).trans (List.append_nil _).symm)
    ((mr.trans (afterRow_members _ _ _ _)).trans (List.append_nil _).symm)
    (fun x hx => ?_) fun x hx => ?_
  · rcases List.mem_append.mp hx with h | h
    · exact (row_plain h).1 x rfl
    · exact (plain _ h).1 x rfl
  · rcases List.mem_append.mp hx with h | h
    · exact absurd rfl ((row_plain h).2 x)
    · exact absurd rfl ((plain _ h).2 x)

/-- What the resume of a host call makes of its write of the outcome. -/
def resumed (st : Strand P) (next : P) : Except String (Machine P) → StrandStep P
  | .ok m => .next (m.setStrand (Strand.goto { st with steps := st.steps + 1, mode := .run } next)) [.host]
  | .error e => .stop (.stuck e)

theorem stepResume {k : Nat} {dest : Place} {ws : List Place} {next : P} {v : Held} (going : m.ended = none)
    (hs : m.strand? st.id = some st) (active : st.completed = false) (owes : st.pending = [])
    (mode : st.mode = .host k dest ws next (some v)) :
    stepStrand c env.unordered m st.id =
      resumed st next (lifecycleWrite (m.emit st.id [.hostResume k]) st.id st.writes (st.reached dest) v) := by
  cases st
  dsimp only at hs active owes mode
  subst active owes mode
  unfold stepStrand
  simp only [going, hs, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The resume of a strand at a host call takes the outcome the host
produced. -/
theorem resumeRepeats {k : Nat} {dest : Place} {ws : List Place} {next : P} {v : Held}
    (rm : Reaches c env.unordered (Machine.start c) m) (rn : Reaches c env.unordered (Machine.start c) n)
    (hs : m.strand? st.id = some st) (active : st.completed = false) (going : m.ended = none)
    (owes : st.pending = []) (mode : st.mode = .host k dest ws next (some v))
    (hn : stepStrand c env.unordered m st.id = .next m₁ e)
    (turn : stepInTurn env.unordered n st.id e = true)
    (ag : ReadsAgree env.unordered m n (commit m₁ e) st.id) :
    Repeats c env m (commit m₁ e) n (.strand st.id) := by
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  rw [stepResume going hs active owes mode] at hn
  cases w : lifecycleWrite (m.emit st.id [.hostResume k]) st.id st.writes (st.reached dest) v with
  | error why =>
    rw [w] at hn
    cases hn
  | ok m₂ =>
    rw [w] at hn
    obtain ⟨rfl, rfl⟩ := StrandStep.next.inj hn
    have p := (Pair.start im inn ag).emit (y := st.id) rfl [.hostResume k]
    have named := write_named p.preL p.agree.recordL w
    obtain ⟨n₂, okn, q, str, ml, mr⟩ := p.write (p := st.reached dest) rfl
      (named_of (x := { kind := .write, place := st.reached dest }) rfl named) w
    have q := q.setStrand (Strand.goto { st with steps := st.steps + 1, mode := .run } next)
      (StepWalk.goto_id _ _) (by
        rw [StepWalk.goto_id]
        exact here_of (str.trans (Machine.emit_strands _ _ _)) (by rw [hs]; rfl))
    have plain : ∀ x ∈ [] ++ [EvKind.hostResume k] ++ written (st.reached dest) v, Plain x := by
      refine plain_append (fun x hx => ?_) fun x hx => written_plain hx
      rw [List.nil_append] at hx
      rw [List.mem_singleton.mp hx]
      exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
    refine Pair.repeats (s := st.id) (added := []) q rfl rfl (stepAt_of ?_ turn)
      ((ml.trans (emit_members _ _ _)).trans (List.append_nil _).symm)
      ((mr.trans (emit_members _ _ _)).trans (List.append_nil _).symm)
      (fun x hx => (plain _ hx).1 x rfl) fun x hx => absurd rfl ((plain _ hx).2 x)
    rw [stepResume (ag.ended.trans going) (ag.strand.trans hs) active owes mode, okn]
    rfl

/-- A strand's step of the class of rows. -/
theorem strandRepeats (rm : Reaches c env.unordered (Machine.start c) m)
    (rn : Reaches c env.unordered (Machine.start c) n) (rows : stepClass c m s = .rows)
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.strand s) := by
  have im := inv_reaches rm (inv_start c)
  obtain ⟨m₁, e, hn, turn, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st, hs, active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st.id = s := StepWalk.found_id hs
  have turn' : stepInTurn env.unordered n st.id e = true := turnAlike (fun i hi => ag.terminates i (by
    rw [hostCount (StepCounts.strandTally im.record hn)]
    exact hi)) turn
  unfold stepClass at rows
  simp only [hs] at rows
  cases owes : st.pending with
  | cons p rest =>
    simp only [owes] at rows
    cases p <;> simp [Pending.stepClass] at rows
  | nil =>
    cases mode : st.mode with
    | run =>
      cases top : st.frames with
      | nil =>
        rw [stepRun going hs active owes mode] at hn
        simp only [rowStep, top] at hn
        cases hn
      | cons f callers =>
        have run := hn
        rw [stepRun going hs active owes mode] at run
        simp only [rowStep, top] at run
        split at run
        · cases run
        · rename_i t evs ctl hrow
          have row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl := hrow
          simp only [owes, mode, top, row] at rows
          rw [stepRow going hs active owes mode top row] at hn
          exact rowRepeats rm rn hs active going owes mode top row rows hn turn' ag
    | joining ids cells next => simp [owes, mode] at rows
    | host k dest ws next produced =>
      cases produced with
      | none =>
        exfalso
        unfold stepStrand at hn
        simp [going, hs, active, exhausted_unordered, owes, mode] at hn
      | some v => exact resumeRepeats rm rn hs active going owes mode hn turn' ag
    | atomic o h seen next => simp [owes, mode] at rows

/-! ## The host's steps -/

theorem hostMay_of (ag : n.ended = m.ended) (may : m.hostMay env.unordered = true) :
    n.hostMay env.unordered = true := by
  simp only [Machine.hostMay, exhausted_unordered] at may ⊢
  rw [ag]
  exact may

/-- The host's production of an outcome. -/
theorem produceRepeats (rm : Reaches c env.unordered (Machine.start c) m)
    (rn : Reaches c env.unordered (Machine.start c) n)
    (step : stepAt c env.unordered m (.host s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.host s) := by
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  change (if m.hostMay env.unordered = true then produceStep env.unordered m s else none) = some m' at step
  split at step
  case isFalse => cases step
  rename_i may
  have count : ((stepEvents m m').filter Event.host).length = [Effect.host].count .host := by
    obtain ⟨u, eq, t⟩ := StepCounts.produceTally im.record step
    rw [eq]
    exact hostCount t
  unfold produceStep at step
  split at step
  · cases step
  rename_i st hs
  split at step
  case h_2 => cases step
  rename_i k dest ws next mode
  split at step
  case isFalse => cases step
  rename_i cond
  dsimp only at step
  split at step
  case h_2 => cases step
  rename_i m₂ made
  cases step
  obtain ⟨active, turn⟩ := Bool.and_eq_true_iff.mp cond
  have turn' : stepInTurn env.unordered n s [.host] = true := turnAlike (fun i hi => ag.terminates i (by
    rw [count]
    exact hi)) turn
  unfold produce at made
  cases w : writePairs (m.emit s [.hostProduce k (env.unordered.inputs.hostOutcome st.origin k)
      (((ws.map st.reached).zip (env.unordered.inputs.hostWrites st.origin k)).map Prod.snd)]) s st.writes
      ((ws.map st.reached).zip (env.unordered.inputs.hostWrites st.origin k)) with
  | error why =>
    rw [w] at made
    cases made
  | ok u =>
    rw [w] at made
    obtain rfl : u.markHost m.trace.size = m₂ := Except.ok.inj made
    have p := (Pair.start im inn ag).emit (y := s) rfl
      [.hostProduce k (env.unordered.inputs.hostOutcome st.origin k)
        (((ws.map st.reached).zip (env.unordered.inputs.hostWrites st.origin k)).map Prod.snd)]
    have pre := writes_grow p.preL p.agree.recordL w
    have marked : (stepEvents m (u.markHost m.trace.size)).map (·.kind) = (stepEvents m u).map (·.kind) := by
      rw [stepEvents_mark pre, List.map_map]
      exact List.map_congr_left fun _ _ => rfl
    obtain ⟨n₂, okn, q, str, ml, mr⟩ := p.writes rfl
      (fun x hx => named_of marked (writes_named p.preL p.agree.recordL w hx)) w
    have hid : st.id = s := StepWalk.found_id hs
    have q := q.mark.setStrand
      { st with mode := .host k dest ws next (some (env.unordered.inputs.hostOutcome st.origin k)) } hid
      (here_of (m := m) (str.trans (Machine.emit_strands _ _ _)) (by
        show (m.strand? st.id).isSome = true
        rw [hid, hs]
        rfl))
    have plain : ∀ x ∈ [] ++ [EvKind.hostProduce k (env.unordered.inputs.hostOutcome st.origin k)
        (((ws.map st.reached).zip (env.unordered.inputs.hostWrites st.origin k)).map Prod.snd)] ++
        ((ws.map st.reached).zip (env.unordered.inputs.hostWrites st.origin k)).flatMap
          (fun x => written x.1 x.2), Plain x := by
      refine plain_append (fun x hx => ?_) fun x hx => writes_plain hx
      rw [List.nil_append] at hx
      rw [List.mem_singleton.mp hx]
      exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
    refine Pair.repeats (s := s) (added := []) q rfl rfl ?_
      ((ml.trans (emit_members _ _ _)).trans (List.append_nil _).symm)
      ((mr.trans (emit_members _ _ _)).trans (List.append_nil _).symm)
      (fun x hx => (plain _ hx).1 x rfl) fun x hx => absurd rfl ((plain _ hx).2 x)
    have made' : produce n s st.writes k (env.unordered.inputs.hostOutcome st.origin k)
        ((ws.map st.reached).zip (env.unordered.inputs.hostWrites st.origin k)) =
          .ok (n₂.markHost n.trace.size) := by
      unfold produce
      rw [okn]
      rfl
    have cond' : (!st.completed && stepInTurn env.unordered n s [.host]) = true :=
      Bool.and_eq_true_iff.mpr ⟨active, turn'⟩
    have found : n.strand? s = some st := ag.strand.trans hs
    show (if n.hostMay env.unordered = true then produceStep env.unordered n s else none) = _
    rw [ite_eq_left (hostMay_of ag.ended may)]
    unfold produceStep
    simp only [found, mode, cond', ↓reduceIte, made']

/-- The event of the host's termination. -/
def terminated (status : Held) : Event :=
  { strand := [], kind := .hostTermination status, origin := [], byHost := true }

theorem terminated_events {x x' : Machine P} {status : Held} (kept : x.record = true)
    (tr : x'.trace = if x.record then x.trace.push (terminated status) else x.trace) :
    x'.trace.toList = x.trace.toList ++ [terminated status] ∧ stepEvents x x' = [terminated status] := by
  have eq : x'.trace.toList = x.trace.toList ++ [terminated status] := by
    rw [tr, ite_eq_left kept, Array.toList_push]
  refine ⟨eq, ?_⟩
  unfold stepEvents
  rw [eq, ← Array.length_toList, List.drop_left]

/-- The host's termination of the execution. -/
theorem terminateRepeats (rm : Reaches c env.unordered (Machine.start c) m)
    (rn : Reaches c env.unordered (Machine.start c) n)
    (step : stepAt c env.unordered m .terminate = some m') (ag : ReadsAgree env.unordered m n m' []) :
    Repeats c env m m' n .terminate := by
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  change (if m.hostMay env.unordered = true then terminateStep env.unordered m else none) = some m' at step
  split at step
  case isFalse => cases step
  rename_i may
  unfold terminateStep at step
  split at step
  case h_2 => cases step
  rename_i k status due
  split at step
  case isFalse => cases step
  rename_i reached
  have e := (Option.some.inj step).symm
  subst e
  obtain ⟨tl, evl⟩ := terminated_events (x := m) (status := status) im.record (x' := commit { m with
      ended := some status
      endedByHost := true
      trace := if m.record then m.trace.push (terminated status) else m.trace } [.host, .ending]) rfl
  obtain ⟨tr, evr⟩ := terminated_events (x := n) (status := status) inn.record (x' := commit { n with
      ended := some status
      endedByHost := true
      trace := if n.record then n.trace.push (terminated status) else n.trace } [.host, .ending]) rfl
  have come := ag.terminates 0 (by
    show 0 < ((stepEvents m (commit { m with
      ended := some status
      endedByHost := true
      trace := if m.record then m.trace.push (terminated status) else m.trace } [.host, .ending])).filter
        Event.host).length
    rw [evl]
    exact Nat.zero_lt_one)
  simp only [terminatesBy, due, Nat.add_zero, decide_eq_decide] at come
  have p := (Pair.start im inn ag).agree
  refine Pair.repeats (s := []) (T := (· = [])) (added := []) (o := m.originOf []) (ks := [.hostTermination status])
    (m₁ := { m with
      ended := some status
      endedByHost := true
      trace := if m.record then m.trace.push (terminated status) else m.trace })
    (n₁ := { n with
      ended := some status
      endedByHost := true
      trace := if n.record then n.trace.push (terminated status) else n.trace })
    ⟨⟨p.recordL, p.recordR, rfl, p.counts, p.strands, p.places, fun act ha =>
      ⟨(p.acts act ha).live, (p.acts act ha).roots, (p.acts act ha).ended⟩⟩,
      ⟨_, tl.symm⟩, ⟨_, tr.symm⟩, ?_, ?_⟩
    rfl rfl ?_ (List.append_nil _).symm (List.append_nil _).symm
    (fun x hx => by cases List.mem_singleton.mp hx) fun x hx => by cases List.mem_singleton.mp hx
  · have alike : ∀ l l' : List Event, l = l' → EventsAlike l l' := fun l _ e => e ▸ .refl l
    exact alike _ _ (evl.trans evr.symm)
  · exact congrArg (List.map (·.kind)) evl
  · show (if n.hostMay env.unordered = true then terminateStep env.unordered n else none) = _
    rw [ite_eq_left (hostMay_of ag.ended may)]
    simp only [terminateStep, due]
    rw [ite_eq_left (come.mpr reached)]
    rfl

end Step

end FrameRows

/-- The frame of reads at the class of rows: a step of the class is taken
alike from every machine that agrees on what it reads. -/
theorem frameRepeatsRows : FrameRepeatsRows := by
  intro C P _ c env m m' n s rm rn rows step ag
  cases s with
  | strand s => exact FrameRows.strandRepeats rm rn rows step ag
  | host s => exact FrameRows.produceRepeats rm rn step ag
  | terminate => exact FrameRows.terminateRepeats rm rn step ag

end Kernel
