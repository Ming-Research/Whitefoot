module

public import Whitefoot.OwnProofs.ExitHoldRow

/-!
# Calls, returns and starts keep the invariant of holding (#1584)

A call pushes a frame at the first node of the callee, whose label is closed; the
caller's frame is moved to its resume point with the label it had. A return pops the
frame, which is open at no statement because a return is no quiet event, a self-tail
transfer does both, and a start makes a strand whose one frame is at the first node of its function.
-/

@[expose] public section


namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands ControlSame

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-- No frame has the activation the next call of an origin begins. -/
theorem act_ne_called {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {y : Strand P} (hy : y ∈ m.strands) {g : Frame P}
    (hg : g ∈ y.frames) (o : StrandId) : g.act ≠ (o, (m.counts o).acts) := by
  intro hact
  have hc := StackOrder.counted reach hy hg
  rw [hact] at hc
  exact Nat.lt_irrefl _ hc

/-- No strand has the identity of the strand an origin starts next. -/
theorem id_ne_started {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {y : Strand P} (hy : y ∈ m.strands) (o : StrandId) :
    y.id ≠ o ++ [(m.counts o).started] := by
  intro hid
  have r := reach.2.2.1.inv.ids y hy
  rw [hid] at r
  exact Nat.lt_irrefl _ (r o (m.counts o).started (List.prefix_refl _))

/-- No frame has the first activation of the strand an origin starts next. -/
theorem act_ne_started {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {y : Strand P} (hy : y ∈ m.strands) {g : Frame P}
    (hg : g ∈ y.frames) (o : StrandId) : g.act ≠ (o ++ [(m.counts o).started], 0) := by
  intro hact
  have r := (reach.2.2.1.allocated hy hg).2
  rw [hact] at r
  exact Nat.lt_irrefl _ (r o (m.counts o).started (List.prefix_refl _))

omit [Code C P] [DecidableEq Ty] in
/-- A frame open at a statement whose head frame was moved along an edge with the label
it had was open before the move. -/
theorem openAt_back {f f' : Frame P} {fn j k : Nat} {b : Body Ty} {x : String}
    (h1 : R.nodeOf f.point = some (fn, j)) (h1' : R.nodeOf f'.point = some (fn, k))
    (hb : R.prog[fn]? = some b)
    (hlab : b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id)
    (ho : OpenAt R f' x) : OpenAt R f x := by
  obtain ⟨ha, t, hl, bound⟩ := openAt_node h1' hb ho
  exact ⟨fn, j, b, h1, hb, ha, t, (hlab ha).symm.trans hl, bound⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame at the first node of a function is open at no statement. -/
theorem not_open_zero {c : Frame P} {fn : Nat} {b : Body Ty} {x : String}
    (hc : R.nodeOf c.point = some (fn, 0)) (hb : R.prog[fn]? = some b) : ¬ OpenAt R c x := by
  intro h
  obtain ⟨ha, _, hl, _⟩ := openAt_node hc hb h
  rw [Body.label_zero b (hasAtomic_pos ha)] at hl
  cases hl

omit [Code C P] [DecidableEq Ty] in
/-- Replacing one strand without adding any keeps the invariant where the bindings of the
roots and the saved destinations are as said. -/
theorem set_inv_da0 {m₂ : Machine P} {st st' : Strand P} (hinv : HoldInv R m) (hmem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (hid : st'.id = st.id)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store)
    (sh' : stackHolding R m₂.store st'.frames st'.holding) (wr' : WRs R m₂.store st')
    (wl' : WLs R st') (pn' : PNs R st')
    (da : ∀ y ∈ m₂.strands, ∀ f ∈ y.frames, ∀ d ∈ f.dests, d.path = [] →
      ∀ a x, Pr R m₂ a x → d.root ≠ .binding a x) : HoldInv R m₂ :=
  set_inv_da (extra := []) hinv hmem (by rw [List.append_nil]; exact hs) hid same sh' wr' wl' pn'
    (fun y hy => by cases hy) (fun y hy => by cases hy) (fun y hy => by cases hy)
    (fun y hy => by cases hy) da

section Controls

variable {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store} {M1 m₂ : Machine P}
  {fn j : Nat} {b : Body Ty} {node : Node Ty} {env : Env} {accs : List Access} {eff e : List Effect}

theorem call_inv {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.call entry args dests resume) M1 fn j b node)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.call entry args dests resume) accs eff = .next m₂ e) : HoldInv R m₂ := by
  have h2 := call_strands hss
  rw [S.hM1s] at h2
  obtain ⟨fn', cb, hentry, hcb⟩ := S.rf.call entry args dests resume rfl
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧
      st'.frames = ({ point := entry, act := (f.origin, (M1.counts f.origin).acts),
                      dests := dests, origin := f.origin } : Frame P) ::
        { f with point := resume } :: callers ∧
      st'.mode = .run ∧ st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, S.hmode, rfl, rfl⟩
  have hr : ∀ a x, Pr R m a x →
      ∀ y, Root.binding a x ≠ Root.binding (f.origin, (M1.counts f.origin).acts) y := by
    intro a x hp y heq
    obtain ⟨y0, hy0, g, hg, hact, _⟩ := hp
    exact act_ne_called reach hy0 hg f.origin (by rw [hact, (Root.binding.inj heq).1, S.hM1c])
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    have hc := call_same hss (hr a x hp)
    rw [S.hM1] at hc
    exact (S.roots a x hp).1.trans hc
  obtain ⟨lp, _, k, hk, hedge⟩ := S.rf.edge
  have hlab := lab_edge hinv S.hmem S.hfr S.rf lp hedge
  have sh0 := hinv.sh st S.hmem
  rw [S.hfr] at sh0
  have sh1 : stackHolding R m.store ({ f with point := resume } :: callers) st.holding :=
    sh_repoint S.rf.point hk S.rf.body hlab rfl sh0
  have hopen : ∀ g ∈ ({ f with point := resume } :: callers : List (Frame P)), ∀ x, OpenAt R g x →
      Pr R m g.act x := by
    intro g hg x ho
    rcases List.mem_cons.mp hg with e1 | hc
    · subst e1
      exact ⟨st, S.hmem, f, by rw [S.hfr]; exact List.mem_cons_self, rfl,
        Or.inl (openAt_back (f' := { f with point := resume }) S.rf.point hk S.rf.body hlab ho)⟩
    · exact ⟨st, S.hmem, g, by rw [S.hfr]; exact List.mem_cons_of_mem _ hc, rfl, Or.inl ho⟩
  have sh2 : stackHolding R m₂.store ({ f with point := resume } :: callers) st.holding := by
    refine sh_congr (store := m.store) _ _ ?_ sh1
    intro g hg x ho
    exact same g.act x (hopen g hg x ho)
  have sh' : stackHolding R m₂.store st'.frames st'.holding := by
    rw [hfr', hh']
    exact sh_enter (by exact hentry) hcb sh2
  have hnew : ∀ a x, Pr R m₂ a x → Pr R m a x := by
    intro a x hp
    obtain ⟨y, hy, hpy⟩ := hp
    have hy2 : y ∈ setL m.strands st' := by rw [← hs]; exact hy
    rcases mem_setL hy2 with ⟨hyx, _⟩ | ⟨hy', _⟩
    · rw [hyx] at hpy
      obtain ⟨g, hg, hact, hop⟩ := hpy
      rw [hfr'] at hg
      rcases hop with ho | ⟨⟨o', hd', seen', next', hm'⟩, _⟩
      · rcases List.mem_cons.mp hg with e1 | hg2
        · rw [e1] at ho
          exact (not_open_zero (by exact hentry) hcb ho).elim
        · rcases List.mem_cons.mp hg2 with e2 | hg3
          · rw [e2] at ho hact
            exact ⟨st, S.hmem, f, by rw [S.hfr]; exact List.mem_cons_self, hact,
              Or.inl (openAt_back (f' := { f with point := resume }) S.rf.point hk S.rf.body hlab ho)⟩
          · exact ⟨st, S.hmem, g, by rw [S.hfr]; exact List.mem_cons_of_mem _ hg3, hact, Or.inl ho⟩
      · rw [hmode'] at hm'
        cases hm'
    · exact ⟨y, hy', hpy⟩
  have da : ∀ y ∈ m₂.strands, ∀ f2 ∈ y.frames, ∀ d ∈ f2.dests, d.path = [] →
      ∀ a x, Pr R m₂ a x → d.root ≠ .binding a x := by
    intro y hy f2 hf2 d hd hpath a x hpx
    have hold := hnew a x hpx
    have hy2 : y ∈ setL m.strands st' := by rw [← hs]; exact hy
    rcases mem_setL hy2 with ⟨hyx, _⟩ | ⟨hy', _⟩
    · rw [hyx, hfr'] at hf2
      rcases List.mem_cons.mp hf2 with e1 | hf3
      · rw [e1] at hd
        exact (S.roots a x hold).2 d hd hpath
      · rcases List.mem_cons.mp hf3 with e2 | hf4
        · rw [e2] at hd
          exact hinv.da st S.hmem f (by rw [S.hfr]; exact List.mem_cons_self) d hd hpath a x hold
        · exact hinv.da st S.hmem f2 (by rw [S.hfr]; exact List.mem_cons_of_mem _ hf4) d hd hpath a
            x hold
    · exact hinv.da y hy' f2 hf2 d hd hpath a x hold
  exact set_inv_da0 hinv S.hmem hs hid same sh' (wr_run hmode') (wl_run hmode')
    (pn_nil (by rw [hp']; exact S.hpend0)) da

theorem ret_inv {r : List Owned} {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.ret r) M1 fn j b node)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.ret r) accs eff = .next m₂ e) : HoldInv R m₂ := by
  obtain ⟨lp, s0, r0, hlast⟩ := S.rf.edge
  have hfm : f ∈ st.frames := by rw [S.hfr]; exact List.mem_cons_self
  have hnoopen : ∀ x, ¬ OpenAt R f x := by
    intro x ho
    obtain ⟨_, t, hl, _⟩ := openAt_node S.rf.point S.rf.body ho
    exact (S.rf.quiet t hl (Ev.ret s0 r0) (Ev.mem_of_getLast? hlast)).2 s0 r0 rfl
  have hne : ∀ a x, Pr R m a x → a ≠ f.act := by
    intro a x hp ha
    have hop := pr_frame reach hp S.hmem hfm ha.symm
    rcases hop with ho | ⟨⟨o', hd', seen', next', hm'⟩, _⟩
    · exact hnoopen x ho
    · rw [S.hmode] at hm'
      cases hm'
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    obtain ⟨o, ho⟩ := pr_ref hinv hp
    have hr : M1.store.root? (.binding a x) = some (.ref ⟨.state o, []⟩) := by
      rw [S.hM1]
      exact Eq.trans (show u.root? (.binding a x) = m.store.root? (.binding a x) from
        (S.roots a x hp).1) ho
    have hc := ret_same hss S.hred (fun y heq => hne a x hp (Root.binding.inj heq).1)
      (fun p hp' => .under hr fun hpath => hinv.da st S.hmem f hfm p hp' hpath a x hp)
    rw [S.hM1] at hc
    exact (S.roots a x hp).1.trans hc
  have sh0 := hinv.sh st S.hmem
  rw [S.hfr] at sh0
  have hpop : stackHolding R m.store callers st.holding := sh_pop sh0 hnoopen
  rcases ret_strands hss with h2 | ⟨hcn, res, hres, h2⟩ | ⟨hcn, _, walk, h2⟩ | ⟨g, rest, hcn, h2⟩
  · rw [S.hM1s] at h2
    exact store_inv hinv h2 same
  · rw [S.hM1s] at h2
    subst hcn
    have hho : st.holding = [] := hpop
    obtain ⟨st', hs, hid, hfr', hh', hmode'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
        st'.id = st.id ∧ st'.frames = [] ∧ st'.holding = st.holding ∧ st'.mode = .run :=
      ⟨_, h2, rfl, rfl, rfl, S.hmode⟩
    have sh' : stackHolding R m₂.store st'.frames st'.holding := by
      rw [hfr', hh']
      exact hho
    exact set_inv hinv S.hmem hs hid same
      (fun a x hp => by obtain ⟨g, hg, _⟩ := hp; rw [hfr'] at hg; cases hg)
      (fun f2 hf2 => by rw [hfr'] at hf2; cases hf2) sh' (wr_run hmode') (wl_run hmode')
      (pn_frames_nil hfr')
  · rw [S.hM1s] at h2
    subst hcn
    have hho : st.holding = [] := hpop
    obtain ⟨st', hs, hid, hfr', hh', hmode'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
        st'.id = st.id ∧ st'.frames = [] ∧ st'.holding = st.holding ∧ st'.mode = .run :=
      ⟨_, h2, rfl, rfl, rfl, S.hmode⟩
    have sh' : stackHolding R m₂.store st'.frames st'.holding := by
      rw [hfr', hh']
      exact hho
    exact set_inv hinv S.hmem hs hid same
      (fun a x hp => by obtain ⟨g, hg, _⟩ := hp; rw [hfr'] at hg; cases hg)
      (fun f2 hf2 => by rw [hfr'] at hf2; cases hf2) sh' (wr_run hmode') (wl_run hmode')
      (pn_frames_nil hfr')
  · rw [S.hM1s] at h2
    subst hcn
    obtain ⟨st', hs, hid, hfr', hh', hmode', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
        st'.id = st.id ∧ st'.frames = g :: rest ∧ st'.holding = st.holding ∧ st'.mode = .run ∧
        st'.pending = st.pending :=
      ⟨_, h2, rfl, rfl, rfl, S.hmode, rfl⟩
    have sh' : stackHolding R m₂.store st'.frames st'.holding := by
      rw [hfr', hh']
      refine sh_congr (store := m.store) _ _ ?_ hpop
      intro g2 hg2 x ho
      exact same g2.act x ⟨st, S.hmem, g2, by rw [S.hfr]; exact List.mem_cons_of_mem _ hg2, rfl,
        Or.inl ho⟩
    have hprS : ∀ a x, PrS R st' a x → Pr R m a x := by
      intro a x hp
      obtain ⟨g2, hg2, hact, hop⟩ := hp
      rw [hfr'] at hg2
      rcases hop with ho | ⟨⟨o', hd', seen', next', hm'⟩, _⟩
      · exact ⟨st, S.hmem, g2, by rw [S.hfr]; exact List.mem_cons_of_mem _ hg2, hact, Or.inl ho⟩
      · rw [hmode'] at hm'
        cases hm'
    have hda : ∀ f2 ∈ st'.frames, ∀ d ∈ f2.dests, ∃ f0 ∈ st.frames, d ∈ f0.dests := by
      intro f2 hf2 d hd
      rw [hfr'] at hf2
      exact ⟨f2, by rw [S.hfr]; exact List.mem_cons_of_mem _ hf2, hd⟩
    exact set_inv hinv S.hmem hs hid same hprS hda sh' (wr_run hmode') (wl_run hmode')
      (pn_nil (by rw [hp']; exact S.hpend0))

/-- A self-tail transfer replaces its frame, which is open at no statement, by
one at the function's first node, whose label is closed. The releases it queues
are of bindings of the activation it replaces [FN-10]. -/
theorem tail_inv {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    {s : StrandId} {es' : List RowEvent} {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es' (.tail entry args rel))
    (S : RowStep R m st f callers u (.tail entry args rel) M1 fn j b node)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.tail entry args rel) accs eff = .next m₂ e) : HoldInv R m₂ := by
  have h2 := tail_strands hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧
      st'.frames = ({ point := entry, act := (f.origin, (M1.counts f.origin).acts),
                      dests := f.dests, origin := f.origin } : Frame P) :: callers ∧
      st'.mode = .run ∧ st'.holding = st.holding ∧
      st'.pending = st.pending ++ (rel.map fun (p, w) => (st.reached p, w)).map
        (fun (p, w) => Pending.release p w) ++ [Pending.drop f.act] :=
    ⟨_, h2, rfl, rfl, S.hmode, rfl, rfl⟩
  have hfm : f ∈ st.frames := by rw [S.hfr]; exact List.mem_cons_self
  have hentry : R.nodeOf entry = some (fn, 0) := S.rf.edge.2
  have hnoopen : ∀ x, ¬ OpenAt R f x := by
    intro x ho
    obtain ⟨_, t, label, _⟩ := openAt_node S.rf.point S.rf.body ho
    exact (S.rf.tail entry args rel rfl).2 t label
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    have hc := tail_same (r := .binding a x) hss fun y heq => by
      obtain ⟨y0, hy0, g, hg, hact, _⟩ := hp
      exact act_ne_called reach hy0 hg f.origin (by rw [hact, (Root.binding.inj heq).1, S.hM1c])
    rw [S.hM1] at hc
    exact (S.roots a x hp).1.trans hc
  have sh0 := hinv.sh st S.hmem
  rw [S.hfr] at sh0
  have sh' : stackHolding R m₂.store st'.frames st'.holding := by
    rw [hfr', hh']
    refine sh_enter (by exact hentry) S.rf.body (sh_congr (store := m.store) _ _ ?_ (sh_pop sh0 hnoopen))
    intro g hg x ho
    exact same g.act x ⟨st, S.hmem, g, by rw [S.hfr]; exact List.mem_cons_of_mem _ hg, rfl, Or.inl ho⟩
  have hprS : ∀ a x, PrS R st' a x → Pr R m a x := by
    intro a x hp
    obtain ⟨g, hg, hact, hop⟩ := hp
    rw [hfr'] at hg
    rcases hop with ho | ⟨⟨o', hd', seen', next', hm'⟩, _⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact (not_open_zero (by exact hentry) S.rf.body ho).elim
      · exact ⟨st, S.hmem, g, by rw [S.hfr]; exact List.mem_cons_of_mem _ hg, hact, Or.inl ho⟩
    · rw [hmode'] at hm'
      cases hm'
  have hda : ∀ f2 ∈ st'.frames, ∀ d ∈ f2.dests, ∃ f0 ∈ st.frames, d ∈ f0.dests := by
    intro f2 hf2 d hd
    rw [hfr'] at hf2
    rcases List.mem_cons.mp hf2 with rfl | hf2
    · exact ⟨f, hfm, hd⟩
    · exact ⟨f2, by rw [S.hfr]; exact List.mem_cons_of_mem _ hf2, hd⟩
  have pn' : PNs R st' := by
    intro g rest hfr p w hit x root
    obtain ⟨rfl, _⟩ := List.cons.inj (hfr'.symm.trans hfr)
    exfalso
    rw [hp', S.hpend0, List.nil_append] at hit
    rcases List.mem_append.mp hit with hnew | last
    · obtain ⟨pw, hpw, eq⟩ := mem_scope_pending hnew
      obtain ⟨x', own⟩ := ScopeOwn.exit_places reach run res rfl pw hpw
      have at' : p = pw.1 := (Pending.release.inj eq).1.trans (Strand.reached_nil S.hred pw.1)
      rw [at', own] at root
      exact act_ne_called reach S.hmem hfm f.origin (by rw [(Root.binding.inj root).1, S.hM1c])
    · cases List.mem_singleton.mp last
  exact set_inv hinv S.hmem hs hid same hprS hda sh' (wr_run hmode') (wl_run hmode') pn'

/-- A start adds a strand whose pending queue is empty. -/
theorem start_out {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)}
    (h : applyControl env M1 st f callers (.start entry args dest n walk) accs eff = .next m₂ e) :
    ∃ S : Strand P, m₂.strands = setL (M1.strands ++ [S])
        { st with frames := { f with point := n, children := f.children ++ [S.id] } :: callers } ∧
      S.id = f.origin ++ [(M1.counts f.origin).started] ∧
      S.frames = [{ point := entry, act := (S.id, 0), origin := S.id }] ∧
      S.mode = .run ∧ S.pending = [] ∧ S.holding = [] := by
  simp only [applyControl] at h
  cases h
  refine ⟨{ id := f.origin ++ [(M1.counts f.origin).started],
            frames := [{ point := entry, act := (f.origin ++ [(M1.counts f.origin).started], 0),
                         origin := f.origin ++ [(M1.counts f.origin).started] }],
            resultTo := dest, resultRelease := walk }, ?_, rfl, rfl, rfl, rfl, rfl⟩
  (rw [setStrand_strands, Machine.emit_strands, setCounts_strands]) <;> rfl

theorem start_inv {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.start entry args dest n walk) M1 fn j b node)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.start entry args dest n walk) accs eff = .next m₂ e) : HoldInv R m₂ := by
  obtain ⟨Sn, h2, hSid, hSfr, hSmode, hSpend, hShold⟩ := start_out hss
  rw [S.hM1s] at h2
  obtain ⟨fn', cb, hentry, hcb⟩ := S.rf.start entry args dest n walk rfl
  obtain ⟨st', hs, hid, hfr', hmode', hh', hp'⟩ : ∃ st' : Strand P,
      m₂.strands = setL (m.strands ++ [Sn]) st' ∧ st'.id = st.id ∧
      st'.frames = { f with point := n, children := f.children ++ [Sn.id] } :: callers ∧
      st'.mode = .run ∧ st'.holding = st.holding ∧ st'.pending = st.pending :=
    ⟨_, h2, rfl, rfl, S.hmode, rfl, rfl⟩
  have hr : ∀ a x, Pr R m a x →
      ∀ y, Root.binding a x ≠ Root.binding (f.origin ++ [(M1.counts f.origin).started], 0) y := by
    intro a x hp y heq
    obtain ⟨y0, hy0, g, hg, hact, _⟩ := hp
    exact act_ne_started reach hy0 hg f.origin (by rw [hact, (Root.binding.inj heq).1, S.hM1c])
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hp
    have hc := start_same hss (hr a x hp)
    rw [S.hM1] at hc
    exact (S.roots a x hp).1.trans hc
  obtain ⟨lp, _, k, hk, hedge⟩ := S.rf.edge
  have hlab := lab_edge hinv S.hmem S.hfr S.rf lp hedge
  have sh0 := hinv.sh st S.hmem
  rw [S.hfr] at sh0
  have sh1 : stackHolding R m.store ({ f with point := n, children := f.children ++ [Sn.id] } :: callers)
      st.holding := sh_repoint S.rf.point hk S.rf.body hlab rfl sh0
  have hopen : ∀ g ∈ ({ f with point := n, children := f.children ++ [Sn.id] } :: callers :
      List (Frame P)), ∀ x, OpenAt R g x → Pr R m g.act x := by
    intro g hg x ho
    rcases List.mem_cons.mp hg with e1 | hc
    · subst e1
      exact ⟨st, S.hmem, f, by rw [S.hfr]; exact List.mem_cons_self, rfl,
        Or.inl (openAt_back (f' := { f with point := n, children := f.children ++ [Sn.id] }) S.rf.point hk
          S.rf.body hlab ho)⟩
    · exact ⟨st, S.hmem, g, by rw [S.hfr]; exact List.mem_cons_of_mem _ hc, rfl, Or.inl ho⟩
  have sh' : stackHolding R m₂.store st'.frames st'.holding := by
    rw [hfr', hh']
    refine sh_congr (store := m.store) _ _ ?_ sh1
    intro g hg x ho
    exact same g.act x (hopen g hg x ho)
  have hSfr' : R.nodeOf (({ point := entry, act := (Sn.id, 0), origin := Sn.id } : Frame P)).point
      = some (fn', 0) := hentry
  have shS : stackHolding R m₂.store Sn.frames Sn.holding := by
    rw [hSfr, hShold]
    exact sh_single hSfr' hcb
  have hs' : m₂.strands = setL (m.strands ++ [Sn]) st' := hs
  have hnew : ∀ a x, Pr R m₂ a x → Pr R m a x ∨ a = f.act := by
    intro a x hp
    obtain ⟨y, hy, hpy⟩ := hp
    left
    have hy2 : y ∈ setL (m.strands ++ [Sn]) st' := by rw [← hs']; exact hy
    rcases mem_setL hy2 with ⟨hyx, _⟩ | ⟨hy', _⟩
    · rw [hyx] at hpy
      obtain ⟨g, hg, hact, hop⟩ := hpy
      rw [hfr'] at hg
      rcases hop with ho | ⟨⟨o', hd', seen', next', hm'⟩, _⟩
      · rcases List.mem_cons.mp hg with e1 | hg2
        · rw [e1] at ho hact
          exact ⟨st, S.hmem, f, by rw [S.hfr]; exact List.mem_cons_self, hact,
            Or.inl (openAt_back (f' := { f with point := n, children := f.children ++ [Sn.id] }) S.rf.point hk
              S.rf.body hlab ho)⟩
        · exact ⟨st, S.hmem, g, by rw [S.hfr]; exact List.mem_cons_of_mem _ hg2, hact, Or.inl ho⟩
      · rw [hmode'] at hm'
        cases hm'
    · rcases List.mem_append.mp hy' with hy3 | hy3
      · exact ⟨y, hy3, hpy⟩
      · have hySn : y = Sn := List.mem_singleton.mp hy3
        rw [hySn] at hpy
        obtain ⟨g, hg, hact, hop⟩ := hpy
        rw [hSfr] at hg
        have e1 : g = { point := entry, act := (Sn.id, 0), origin := Sn.id } := List.mem_singleton.mp hg
        rcases hop with ho | ⟨⟨o', hd', seen', next', hm'⟩, _⟩
        · rw [e1] at ho
          exact (not_open_zero hSfr' hcb ho).elim
        · rw [hSmode] at hm'
          cases hm'
  have hdest : ∀ y ∈ m₂.strands, ∀ f2 ∈ y.frames, ∀ d ∈ f2.dests,
      ∃ y0 ∈ m.strands, ∃ f0 ∈ y0.frames, d ∈ f0.dests := by
    intro y hy f2 hf2 d hd
    have hy2 : y ∈ setL (m.strands ++ [Sn]) st' := by rw [← hs']; exact hy
    rcases mem_setL hy2 with ⟨hyx, _⟩ | ⟨hy', _⟩
    · rw [hyx, hfr'] at hf2
      rcases List.mem_cons.mp hf2 with e1 | hf3
      · rw [e1] at hd
        exact ⟨st, S.hmem, f, by rw [S.hfr]; exact List.mem_cons_self, hd⟩
      · exact ⟨st, S.hmem, f2, by rw [S.hfr]; exact List.mem_cons_of_mem _ hf3, hd⟩
    · rcases List.mem_append.mp hy' with hy3 | hy3
      · exact ⟨y, hy3, f2, hf2, hd⟩
      · have hySn : y = Sn := List.mem_singleton.mp hy3
        rw [hySn, hSfr] at hf2
        have e1 : f2 = { point := entry, act := (Sn.id, 0), origin := Sn.id } := List.mem_singleton.mp hf2
        rw [e1] at hd
        first | cases hd | simp at hd
  exact set_inv_da (extra := [Sn]) hinv S.hmem hs' hid same sh' (wr_run hmode') (wl_run hmode')
    (pn_nil (by rw [hp']; exact S.hpend0))
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact shS)
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact wr_run hSmode)
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact wl_run hSmode)
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact pn_nil hSpend)
    (da_new reach hinv S.hmem S.hfr hnew hdest)

end Controls

end Hold
end Kernel
