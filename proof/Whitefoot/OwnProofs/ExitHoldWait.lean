module

public import Whitefoot.OwnProofs.ExitHoldPend

/-!
# A strand that waits keeps the invariant of holding (#1584)

A strand waits for a join or for an atomic statement to take effect.

* The step of a strand at an atomic statement reads a word of the guard or tries
  the guard again, which changes only the words read; or the statement takes effect,
  which moves the frame to the node where the statement is open and gives the strand
  the statement's objects, its bindings already referencing them.
* The step of a strand at a join writes the results of the strands joined to
  places that are own-mode bindings, which no atomic statement binds, and ends the
  activations of strands that have completed and so have no frame; the strand goes on
  at the successor of the node, whose label is the node's.

Neither step writes the root of an open or awaited statement's binding.
-/

@[expose] public section


namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The step of a strand at an atomic statement -/

/-- A step of a strand waiting at an atomic statement reads a word or tries the guard
again, the strand keeping its frames, queue and what it holds, or takes effect, the guard
having read every word and no other strand holding an object of the statement: the strand is then
read-only as the header is. -/
theorem atomic_out {c : C} {env : Env} {m₂ : Machine P} {s : StrandId} {st : Strand P}
    {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} {g : Frame P}
    {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ st'.id = st.id ∧ st'.pending = st.pending ∧
      ((st'.holding = st.holding ∧ st'.frames = st.frames ∧ ∃ seen', st'.mode = .atomic o hd seen' next ∧
          st'.readOnly = st.readOnly) ∨
        (st'.holding = hd.held o ∧ st'.mode = .run ∧ st'.frames = { g with point := next } :: rest ∧
          hd.words[seen.length]? = none ∧
          (hd.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false ∧
          st'.readOnly = hd.readOnly)) := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact Strands.pick (Machine.emit_strands _ _ _) ⟨rfl, hp.symm, .inl ⟨rfl, rfl, _, rfl, rfl⟩⟩
    · cases h
  · rename_i words
    split at h
    · cases h
    · rename_i free
      split at h
      · cases h
      · cases h
        refine Strands.pick (Machine.emit_strands _ _ _)
          ⟨?_, ?_, .inr ⟨?_, ?_, ?_, words, Bool.eq_false_iff.mpr free, ?_⟩⟩ <;>
          simp [Strand.goto, hfr, hp]
      · split at h
        · cases h
          exact Strands.pick rfl ⟨rfl, hp.symm, .inl ⟨rfl, rfl, _, rfl, rfl⟩⟩
        · cases h

/-- The statement a strand waits for takes effect: the frame moves to the node where the
statement is open, its objects are held, and its bindings reference them. -/
theorem atomic_inv {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m) {s : StrandId} {st : Strand P}
    {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P} {g : Frame P}
    {rest : List (Frame P)} {m₂ : Machine P} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest) (hh0 : st.holding = [])
    (hwait : AtomicWait R.prog R.nodeOf g next) (h : stepStrand R.code R.env m s = .next m₂ e) :
    HoldInv R m₂ := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hstore : m₂.store = m.store := StackOrder.atomic_store hend hs hc hx hp hm h
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store :=
    fun a x _ => RootKept.Same.of_eq hstore
  obtain ⟨st', hstr, hid, hpend, hcase⟩ := atomic_out hend hs hc hx hp hm hfr h
  rcases hcase with ⟨hhold, hfr', seen', hmd, _⟩ | ⟨hhold, hmd, hfr', _⟩
  · refine keep_inv hinv hmem hstr hid hfr' hhold ?_ ?_ (fun it hit => Or.inl (by rw [← hpend]; exact hit)) same
    · intro o' hd' seen'' next' h'
      rw [hmd] at h'
      cases h'
      exact ⟨seen, hm⟩
    · intro ids next' h'
      rw [hmd] at h'
      cases h'
  · obtain ⟨fn, j, b, node, hn1, hb, hnode, ⟨k, hn2, _⟩, x, hh', gd, hlast⟩ := hwait
    have hbeg : BeginTarget R g x := ⟨fn, j, b, node, hn1, hb, hnode, hh', gd, hlast⟩
    have ha : b.hasAtomic = true := hasAtomic_of_begin hnode hlast
    obtain ⟨hlj, hlk⟩ := (hinv.wl st hmem).2 o hd seen next g rest hm hfr fn j k b x hn1 hn2 hb ha hbeg
    have nd := Body.binders_nodup (Guards.atomicsFormed_of_form reach.1.2.1 hb)
    have bound : ∀ y, y ∈ b.statementBinders x ↔ BeginAt R g y := fun y =>
      (Body.statementBinders_begun nd (List.mem_of_getElem? hnode) (Ev.mem_of_getLast? hlast)).trans
        ⟨fun mem => ⟨fn, j, b, node, hn1, hb, hnode, _, hlast, mem⟩, beginAt_mem hn1 hb hnode hlast⟩
    have named : NamesAll m.store g.act x (b.statementBinders x) (hd.held o) := by
      obtain ⟨target, names, all⟩ := hinv.wr st hmem o hd seen next g rest hm hfr
      refine ⟨⟨o, rfl, target x hbeg⟩, fun y hy => names y ((bound y).mp hy), fun i mem => ?_⟩
      obtain ⟨y, begins, root⟩ := all i mem
      exact ⟨y, (bound y).mpr begins, root⟩
    have sh0 := hinv.sh st hmem
    rw [hfr, hh0] at sh0
    have sh' : stackHolding R m₂.store st'.frames st'.holding := by
      rw [hfr', hhold, hstore]
      exact sh_take (f := g) (f' := { g with point := next }) hn1 hn2 hb ha hlj hlk rfl named sh0
    have hprS : ∀ a x', PrS R st' a x' → Pr R m a x' := by
      intro a x' hpx
      obtain ⟨g'', hg'', hact, hop⟩ := hpx
      rw [hfr'] at hg''
      rcases hop with ho | ⟨⟨o', h', seen', next', hmo⟩, _⟩
      · rcases List.mem_cons.mp hg'' with he | hr
        · rw [he] at ho hact
          obtain ⟨fn', j', b', hn', hb', _, t, hl', mem⟩ := ho
          have e1 : (fn, k) = (fn', j') := Option.some.inj (hn2.symm.trans hn')
          have efn : fn = fn' := (Prod.mk.inj e1).1
          have ek : k = j' := (Prod.mk.inj e1).2
          rw [← efn] at hb'
          have eb : b = b' := Option.some.inj (hb.symm.trans hb')
          rw [← ek, ← eb] at hl'
          have ex : x = t := Option.some.inj (Option.some.inj (hlk.symm.trans hl'))
          rw [← ex, ← eb] at mem
          exact ⟨st, hmem, g, by rw [hfr]; exact List.mem_cons_self, hact,
            Or.inr ⟨⟨o, hd, seen, next, hm⟩, rest, hfr, (bound x').mp mem⟩⟩
        · exact ⟨st, hmem, g'', by rw [hfr]; exact List.mem_cons_of_mem _ hr, hact, Or.inl ho⟩
      · rw [hmd] at hmo
        cases hmo
    have wr' : WRs R m₂.store st' := by
      intro o' hd' seen'' next' g' rest' hmode
      rw [hmd] at hmode
      cases hmode
    have wl' : WLs R st' := by
      refine ⟨?_, ?_⟩
      · intro ids next' g' rest' hmode
        rw [hmd] at hmode
        cases hmode
      · intro o' hd' seen'' next' g' rest' hmode
        rw [hmd] at hmode
        cases hmode
    have pn' : PNs R st' := by
      intro g' rest' hfr2 p w hit x' hroot' fn' j' b' hn' hb'
      have e0 := hfr'.symm.trans hfr2
      obtain ⟨e1, e2⟩ := List.cons.inj e0
      rw [← e1] at hn' hroot'
      have e3 : (fn, k) = (fn', j') := Option.some.inj (hn2.symm.trans hn')
      have efn : fn = fn' := (Prod.mk.inj e3).1
      rw [← efn] at hb'
      have eb : b = b' := Option.some.inj (hb.symm.trans hb')
      rw [← eb]
      rw [hpend] at hit
      exact hinv.pn st hmem g rest hfr p w hit x' hroot' fn j b hn1 hb
    exact set_inv hinv hmem hstr hid same hprS (da_repoint hfr hfr') sh' wr' wl' pn'

/-! ## The step of a strand at a join -/

/-- The step of a strand at a join writes the joined strands' results, ends their
activations and goes on at the next point. -/
theorem joining_out {c : C} {env : Env} {m₂ : Machine P} {s : StrandId} {st : Strand P}
    {e : List Effect} {ids : List StrandId} {next : P} {g : Frame P} {rest : List (Frame P)}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .joining ids [] next)
    (hfr : st.frames = g :: rest) (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ st'.id = st.id ∧ st'.pending = [] ∧
      st'.holding = st.holding ∧ st'.mode = .run ∧ st'.frames = { g with point := next } :: rest ∧
      st'.readOnly = st.readOnly := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      exact Strands.pick (by simp only [Machine.dropActivations, Machine.emit_strands, joinResults_strands _ _ _ h₄,
        reduceCells_strands _ _ _ _ h₃]) (by simp [Strand.goto, hfr])
    · cases h
  · cases h

/-- A join that takes a step has no strand it still waits for. -/
theorem joining_done {c : C} {env : Env} {m₂ : Machine P} {s : StrandId} {st : Strand P}
    {e : List Effect} {ids : List StrandId} {next : P} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted env = false)
    (hp : st.pending = []) (hm : st.mode = .joining ids [] next)
    (h : stepStrand c env m s = .next m₂ e) : waitingAtJoin m ids = none := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  cases hw : waitingAtJoin m ids with
  | none => rfl
  | some i =>
    first
      | (simp only [hw] at h; done)
      | (simp only [hw] at h; cases h)

/-- The results a join writes leave a root the place of each of them spares. -/
theorem joinPhase_same {s : StrandId} {sr : StrandReach} {r : Root}
    {ids : List StrandId} {m3 m4 : Machine P} (hj : joinResults m3 s sr ids = .ok m4)
    (hsp : ∀ i ∈ ids, ∀ x ∈ m3.strands, x.id = i → ∀ d, x.resultTo = some d →
      StoreSame.Spares m3.store r d)
    (hsr : sr.redirect = []) : RootKept.Same r m3.store m4.store := by
  refine StoreSame.joinResults_same ids m3 m4 hj ?_
  intro i hi x hx hxi d hd
  have e : d.redirectBy sr.redirect = d := by
    rw [hsr]
    first | rfl | simp [Place.redirectBy]
  rw [e]
  exact hsp i hi x hx hxi d hd

/-- Ending activations after the event that records them keeps a root no ended activation
names. -/
theorem tail_same {r : Root} {m4 : Machine P} {s : StrandId} {acts : List ActId}
    {k : List EvKind} {X : Strand P} (hact : ∀ a ∈ acts, ∀ y, r ≠ Root.binding a y) :
    RootKept.Same r m4.store (((m4.emit s k).dropActivations acts).setStrand X).store := by
  have h := StoreSame.dropActivations_same (m4.emit s k) acts hact
  rw [Machine.emit_store] at h
  exact h

/-- The step of a strand at a join keeps a root the place of each result spares, when no
joined strand's first activation owns it. -/
theorem joining_same {c : C} {env : Env} {m₂ : Machine P} {s : StrandId} {st : Strand P}
    {e : List Effect} {ids : List StrandId} {next : P} {r : Root}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .joining ids [] next)
    (hred : st.redirect = [])
    (hsp : ∀ i ∈ ids, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      StoreSame.Spares m.store r d)
    (hact : ∀ i ∈ ids, ∀ y, r ≠ Root.binding (i, 0) y)
    (h : stepStrand c env m s = .next m₂ e) : RootKept.Same r m.store m₂.store := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      simp only [reduceCells_nil] at h₃
      cases h₃
      have s1 := joinPhase_same (r := r) h₄
        (fun i hi x hx' hxi d hd => by
          rw [Machine.emit_store]
          exact hsp i hi x (by simpa only [Machine.emit_strands] using hx') hxi d hd)
        (reach_redirect_nil _ hred)
      rw [Machine.emit_store] at s1
      refine s1.trans ?_
      exact tail_same (fun a ha y => by
        obtain ⟨i, hi, hia⟩ := List.mem_map.mp ha
        rw [← hia]
        exact hact i hi y)
    · cases h
  · cases h

/-- The result of a joined strand goes to an own-mode binding of the joining frame, which
no atomic statement binds. -/
theorem result_ne {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {st : Strand P} (hmem : st ∈ m.strands) {g : Frame P}
    (hg : g ∈ st.frames) {i : StrandId} {y : Strand P}
    (hchild : ChildOf R.tc R.prog R.nodeOf m.strands g i) (hy : strandAt m.strands i = some y)
    {name : String} (hres : y.resultTo = some (Place.binding g.act name)) {a : ActId} {x : String}
    (hpr : Pr R m a x) : Root.binding g.act name ≠ Root.binding a x := by
  intro heq
  obtain ⟨e1, e2⟩ := Root.binding.inj heq
  obtain ⟨y', hy', hk⟩ := hchild
  have eyy : y' = y := Option.some.inj (hy'.symm.trans hy)
  rw [eyy] at hk
  obtain ⟨fn, k, b, t, hn, hb, hdecl, _⟩ := hk name hres
  have hp := pr_frame reach hpr hmem hg e1
  obtain ⟨fn', j', b', hn', hb', hx'⟩ : ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧
      R.prog[fn]? = some b ∧ x ∈ b.atomicBinders := by
    rcases hp with ho | ⟨_, rest, _, hbg⟩
    · exact ho.binder
    · exact hbg.binder
  have e3 : (fn, k) = (fn', j') := Option.some.inj (hn.symm.trans hn')
  have efn : fn = fn' := (Prod.mk.inj e3).1
  rw [← efn] at hb'
  have eb : b = b' := Option.some.inj (hb.symm.trans hb')
  obtain ⟨t', ht'⟩ := Guards.binder_ref reach.1.2.2.2.1 hb' hx'
  rw [← eb, ← e2, hdecl] at ht'
  have e4 := (Prod.mk.inj (Option.some.inj ht')).2
  cases e4

/-- The step of a strand at a join keeps the invariant. -/
theorem joining_inv {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m) {s : StrandId} {st : Strand P}
    {e : List Effect} {ids : List StrandId} {next : P} {g : Frame P} {rest : List (Frame P)}
    {m₂ : Machine P} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (hj : Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (h : stepStrand R.code R.env m s = .next m₂ e) : HoldInv R m₂ := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hgm : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have hsh := (reached_inv1 reach.1 reach.2.2.1).1
  have homes := hj.home reach.2.2.1
  have nd := hsh.1
  have hred : st.redirect = [] := (hsh.2.2 st hmem).redirect
  obtain ⟨st', hstr, hid, hpend, hhold, hmd, hfr', _⟩ := joining_out hend hs hc hx hp hm hfr h
  have hw := joining_done hend hs hc hx hp hm h
  have hdone : ∀ i ∈ ids, ∀ y, m.strand? i = some y → y.completed = true := by
    intro i hi y hy
    have hw' : ids.find? (fun i => match m.strand? i with | some x => !x.completed | none => false)
        = none := hw
    have := List.find?_eq_none.mp hw' i hi
    simp only [hy] at this
    cases hcmp : y.completed
    · simp [hcmp] at this
    · rfl
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := by
    intro a x hpr
    refine joining_same hend hs hc hx hp hm hred ?_ ?_ h
    · intro i hi x' hx' hxi d hd
      refine .other fun hroot => ?_
      have hsa : strandAt m.strands i = some x' := by
        rw [← hxi]
        exact strand?_of_nodup nd hx'
      obtain ⟨fn0, j0, b0, node0, hn0, hb0, hnode0, hnext, hcases, hchild⟩ := hj
      rcases hcases with ⟨hlastj, hnone⟩ | ⟨name, i0, y, hlastj, hids, hy, hres⟩
      · have hn := hnone i hi
        rw [hsa] at hn
        simp [hd] at hn
      · have hi0 : i = i0 := by
          rw [hids] at hi
          exact List.mem_singleton.mp hi
        rw [hi0] at hsa
        have hxy : x' = y := Option.some.inj (hsa.symm.trans hy)
        rw [hxy, hres] at hd
        have hdd : d = Place.binding g.act name := (Option.some.inj hd).symm
        rw [hdd] at hroot
        exact result_ne reach hmem hgm (hchild i0 (by rw [hids]; exact List.mem_singleton_self _)) hy hres
          hpr hroot
    · intro i hi y heq
      obtain ⟨e1, _⟩ := Root.binding.inj heq
      obtain ⟨y0, hy0, g0, hg0, hga, _⟩ := hpr
      have own := (reached_inv1 reach.1 reach.2.2.1).2 y0 hy0 g0 hg0
      have hid0 : y0.id = i := by
        rw [← own.1, hga, e1]
        exact homes i hi
      have hsy : m.strand? i = some y0 := by
        rw [← hid0]
        exact strand?_of_nodup nd hy0
      have hdn := (hsh.2.2 y0 hy0).done (hdone i hi y0 hsy)
      rw [hdn] at hg0
      cases hg0
  obtain ⟨fn, j, b, node, hn1, hb, hnode, ⟨k, hn2, _⟩, _, _⟩ := hj
  have hlab := (hinv.wl st hmem).1 ids next g rest hm hfr fn j k b hn1 hn2 hb
  have hprS : ∀ a x', PrS R st' a x' → Pr R m a x' := by
    intro a x' hpx
    obtain ⟨g'', hg'', hact, hop⟩ := hpx
    rw [hfr'] at hg''
    rcases hop with ho | ⟨⟨o', h', seen', next', hmo⟩, _⟩
    · rcases List.mem_cons.mp hg'' with he | hr
      · rw [he] at ho hact
        obtain ⟨fn', j', b', hn', hb', ha', t, hl', bound⟩ := ho
        have e1 : (fn, k) = (fn', j') := Option.some.inj (hn2.symm.trans hn')
        have efn : fn = fn' := (Prod.mk.inj e1).1
        have ek : k = j' := (Prod.mk.inj e1).2
        rw [← efn] at hb'
        have eb : b = b' := Option.some.inj (hb.symm.trans hb')
        rw [← eb] at ha' bound
        rw [← ek, ← eb] at hl'
        rw [hlab ha'] at hl'
        exact ⟨st, hmem, g, hgm, hact, Or.inl ⟨fn, j, b, hn1, hb, ha', t, hl', bound⟩⟩
      · exact ⟨st, hmem, g'', by rw [hfr]; exact List.mem_cons_of_mem _ hr, hact, Or.inl ho⟩
    · rw [hmd] at hmo
      cases hmo
  have sh' : stackHolding R m₂.store st'.frames st'.holding := by
    have sh0 := hinv.sh st hmem
    rw [hfr] at sh0
    rw [hfr', hhold]
    have sh1 : stackHolding R m.store ({ g with point := next } :: rest) st.holding :=
      sh_repoint (f' := { g with point := next }) hn1 hn2 hb hlab rfl sh0
    refine sh_congr (store := m.store) _ _ ?_ sh1
    intro g'' hg'' x' ho
    have hg2 : g'' ∈ st'.frames := by rw [hfr']; exact hg''
    exact same g''.act x' (hprS g''.act x' ⟨g'', hg2, rfl, Or.inl ho⟩)
  have wr' : WRs R m₂.store st' := by
    intro o' hd' seen'' next' g' rest' hmode
    rw [hmd] at hmode
    cases hmode
  have wl' : WLs R st' := by
    refine ⟨?_, ?_⟩
    · intro ids' next' g' rest' hmode
      rw [hmd] at hmode
      cases hmode
    · intro o' hd' seen'' next' g' rest' hmode
      rw [hmd] at hmode
      cases hmode
  have pn' : PNs R st' := by
    intro g' rest' hfr2 p w hit
    rw [hpend] at hit
    cases hit
  exact set_inv hinv hmem hstr hid same hprS (da_repoint hfr hfr') sh' wr' wl' pn'

end Hold
end Kernel
