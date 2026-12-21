import Whitefoot.OwnProofs.ExitHoldBase
import Whitefoot.OwnProofs.ExitStoreSame
import Whitefoot.OwnProofs.ExitPending
import Whitefoot.OwnProofs.ExitControlSame

/-!
# A step a strand owes keeps the invariant of holding (#1584)

A strand with pending work takes its first entry before any row: a release of
a place, an end of life, or the end of an activation. No such step writes the
root of a statement's binding that holds a reference: an object's place is no
binding, the places a scope exit queues are bindings that no statement binds
(`PNs`), a discarded result's place is a machine name, the end of life of
an object gives its state to no receiver, and the activation a drop ends has
no frame left. The work the step adds is the end of an object's handles, which
queues only objects' ends of life and releases of their roots.
-/

namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-! ## The work the ends of handles queue -/

theorem endHandle_pend {m m' : Machine P} {s : StrandId} {o : ObjId} {recv : Option Place}
    {pend : List Pending} (h : endHandle m s o recv = .ok (m', pend)) :
    ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r := by
  unfold endHandle at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro it hit; simp at hit; done)
    | (cases h; intro it hit; simp at hit; exact ⟨_, _, hit⟩)

theorem endHandles_pend {s : StrandId} : ∀ (os : List ObjId) (m m' : Machine P) (pend : List Pending),
    endHandles m s os = .ok (m', pend) → ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r
  | [], m, m', pend, h => by
    simp only [endHandles] at h
    cases h
    intro it hit
    simp at hit
  | o :: os, m, m', pend, h => by
    simp only [endHandles] at h
    cases h1 : endHandle m s o none with
    | error e => simp [h1] at h
    | ok r1 =>
      obtain ⟨m2, p⟩ := r1
      cases h2 : endHandles m2 s os with
      | error e => simp [h1, h2] at h
      | ok r2 =>
        obtain ⟨m3, q⟩ := r2
        simp only [h1, h2] at h
        cases h
        intro it hit
        rcases List.mem_append.mp hit with hp | hq
        · exact endHandle_pend h1 it hp
        · exact endHandles_pend os m2 m3 q h2 it hq

/-- The ends of handles a release or a completed statement owes are ends of life. -/
theorem release_pend {walk : Owned → List ObjId} {m m' : Machine P} {s : StrandId} {p : Place}
    {pend : List Pending} (h : release walk m s p = .ok (m', pend)) :
    ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro it hit; simp at hit; done)
    | exact endHandles_pend _ _ _ _ h

theorem completeStatement_pend {s : StrandId} : ∀ (os : List ObjId) (m m' : Machine P) (pend : List Pending),
    completeStatement m s os = .ok (m', pend) → ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r
  | [], m, m', pend, h => by
    simp only [completeStatement] at h
    cases h
    intro it hit
    simp at hit
  | o :: os, m, m', pend, h => by
    simp only [completeStatement] at h
    cases h1 : endHandle (m.emit s [.atomicEnd o]) s o none with
    | error e => simp [h1] at h
    | ok r1 =>
      obtain ⟨m2, p⟩ := r1
      cases h2 : completeStatement m2 s os with
      | error e => simp [h1, h2] at h
      | ok r2 =>
        obtain ⟨m3, q⟩ := r2
        simp only [h1, h2] at h
        cases h
        intro it hit
        rcases List.mem_append.mp hit with hp | hq
        · exact endHandle_pend h1 it hp
        · exact completeStatement_pend os m2 m3 q h2 it hq

/-- An end of life queues only the release of its object's root. -/
theorem endOfLife_pend {m m' : Machine P} {s : StrandId} {o : ObjId} {recv : Option Place}
    {pend : List Pending} (h : endOfLife m s o recv = .ok (m', pend)) :
    ∀ it ∈ pend, ∃ k o' w, it = Pending.release ⟨k.root o', []⟩ w := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro it hit; simp at hit; done)
    | (cases h; intro it hit; simp at hit; exact ⟨_, _, _, hit⟩)

/-! ## Pending items and the roots of statements -/

theorem objRoot_ne {k : ObjKind} {o : ObjId} {a : ActId} {x : String} :
    (⟨k.root o, []⟩ : Place).root ≠ .binding a x := by
  intro h
  cases k <;> simp [ObjKind.root] at h

theorem prS_of_same {st st' : Strand P} (hf : st'.frames = st.frames) (hm : st'.mode = st.mode)
    {a : ActId} {x : String} : PrS R st' a x → PrS R st a x := by
  intro h
  obtain ⟨g, hg, hact, hp⟩ := h
  refine ⟨g, by rw [← hf]; exact hg, hact, ?_⟩
  rcases hp with ho | ⟨⟨o, hd, seen, next, hm'⟩, rest, hfr, hb⟩
  · exact .inl ho
  · exact .inr ⟨⟨o, hd, seen, next, hm.symm.trans hm'⟩, rest, hf.symm.trans hfr, hb⟩

theorem mem_strands_set {m' : Machine P} {st' : Strand P} {extra : List (Strand P)}
    (hs : m'.strands = setL (m.strands ++ extra) st') :
    ∀ y ∈ m'.strands, y = st' ∨ y ∈ m.strands ∨ y ∈ extra := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨hyx, _⟩ | ⟨hy', _⟩
  · exact .inl hyx
  · rcases List.mem_append.mp hy' with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem strand_eq_of_id (reach : R.Reached m) {y z : Strand P} (hy : y ∈ m.strands)
    (hz : z ∈ m.strands) (e : y.id = z.id) : y = z := by
  have ids := (reached_inv1 reach.1 reach.2.2.1).1.1
  have h1 := strand?_of_nodup ids hy
  have h2 := strand?_of_nodup ids hz
  rw [e] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- A step that replaces a strand by one of the same frames, holding and mode, queuing work
that is no release of a binding of a statement, and keeps the roots of open and awaited
bindings, keeps the invariant. -/
theorem pend_inv (reach : R.Reached m) (hinv : HoldInv R m) {st st' : Strand P} {m₃ : Machine P}
    (hmem : st ∈ m.strands) (hm₃ : m₃.strands = m.strands) (hid : st'.id = st.id)
    (hf : st'.frames = st.frames) (hh : st'.holding = st.holding) (hm : st'.mode = st.mode)
    (hpend : ∀ it ∈ st'.pending, it ∈ st.pending ∨
      ∀ q w, it = Pending.release q w → ∀ a x, q.root ≠ .binding a x)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₃.store) :
    HoldInv R (m₃.setStrand st') := by
  have hs : (m₃.setStrand st').strands = setL m.strands st' := by
    rw [setStrand_strands, hm₃]
  have hs' : (m₃.setStrand st').strands = setL (m.strands ++ []) st' := by
    rw [List.append_nil]; exact hs
  have same' : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store (m₃.setStrand st').store :=
    fun a x h => same a x h
  have hprS : ∀ a x, PrS R st' a x → Pr R m a x := fun a x h => ⟨st, hmem, prS_of_same hf hm h⟩
  have hpr : ∀ a x, Pr R (m₃.setStrand st') a x → Pr R m a x := by
    intro a x h
    obtain ⟨y, hy, hp⟩ := h
    rcases mem_strands_set hs' y hy with rfl | hy' | hy'
    · exact hprS a x hp
    · exact ⟨y, hy', hp⟩
    · cases hy'
  have sh' : stackHolding R (m₃.setStrand st').store st'.frames st'.holding := by
    rw [hf, hh]
    refine sh_congr (store := m.store) st.frames st.holding ?_ (hinv.sh st hmem)
    intro g hg x ho
    exact same' g.act x ⟨st, hmem, g, hg, rfl, Or.inl ho⟩
  have wr' : WRs R (m₃.setStrand st').store st' := by
    intro o hd seen next g rest hmode hfr x hb
    have hm' : st.mode = .atomic o hd seen next := hm.symm.trans hmode
    have hfr' : st.frames = g :: rest := hf.symm.trans hfr
    have pr : Pr R m g.act x :=
      ⟨st, hmem, g, by rw [hfr']; exact List.mem_cons_self, rfl,
        Or.inr ⟨⟨o, hd, seen, next, hm'⟩, rest, hfr', hb⟩⟩
    exact Eq.trans (same' g.act x pr :
        (m₃.setStrand st').store.root? (.binding g.act x) = m.store.root? (.binding g.act x))
      (hinv.wr st hmem o hd seen next g rest hm' hfr' x hb)
  have wl' : WLs R st' := by
    obtain ⟨w1, w2⟩ := hinv.wl st hmem
    exact ⟨fun ids next g rest hmode hfr => w1 ids next g rest (hm.symm.trans hmode) (hf.symm.trans hfr),
      fun o hd seen next g rest hmode hfr => w2 o hd seen next g rest (hm.symm.trans hmode) (hf.symm.trans hfr)⟩
  have pn' : PNs R st' := by
    intro g rest hfr p w hit x hroot fn j b hn hb
    rcases hpend _ hit with hold | hnew
    · exact hinv.pn st hmem g rest (hf.symm.trans hfr) p w hold x hroot fn j b hn hb
    · exact absurd hroot (hnew p w rfl g.act x)
  obtain ⟨hsh, hwr, hwl, hpn⟩ := inv_set (st := st) (extra := []) hinv hs' hid hmem same' sh' wr' wl' pn'
    (fun y hy => by cases hy) (fun y hy => by cases hy) (fun y hy => by cases hy) (fun y hy => by cases hy)
  refine ⟨hsh, hwr, hwl, hpn, ?_⟩
  intro y hy f hf' d hd hpath a x hpx
  rcases mem_strands_set hs' y hy with rfl | hy' | hy'
  · exact hinv.da st hmem f (by rw [← hf]; exact hf') d hd hpath a x (hpr a x hpx)
  · exact hinv.da y hy' f hf' d hd hpath a x (hpr a x hpx)
  · cases hy'

/-! ## What the head of the queue can be -/

/-- No place a strand owes a release of is the root of an open or awaited binding. -/
theorem due_release_ne (reach : R.Reached m) (hinv : HoldInv R m) {st : Strand P}
    (hmem : st ∈ m.strands) {q : Place} {w : Owned → List ObjId} {tail : List Pending}
    (hd : ExitHistory.DueHead R st.id st.frames (.release q w) tail)
    (hq : Pending.release q w ∈ st.pending) {a : ActId} {x : String} (hpr : Pr R m a x) :
    q.root ≠ .binding a x := by
  intro hroot
  rcases hd with ⟨k, o, hqo⟩ | ⟨f, callers, hfr, hb⟩ | ⟨a', hfr, ha1, hqd, ht⟩
  · rw [hqo] at hroot
    exact objRoot_ne hroot
  · obtain ⟨x', hx', _⟩ := hb
    rw [hx'] at hroot
    obtain ⟨e1, e2⟩ := Root.binding.inj hroot
    have hfm : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
    have hp := pr_frame reach hpr hmem hfm e1
    have hx := hinv.pn st hmem f callers hfr q w hq x' hx'
    rcases hp with ho | ⟨_, rest, _, hbg⟩
    · obtain ⟨fn, j, b, h1, h2, h3⟩ := ho.binder
      exact hx fn j b h1 h2 (by rw [e2]; exact h3)
    · obtain ⟨fn, j, b, h1, h2, h3⟩ := hbg.binder
      exact hx fn j b h1 h2 (by rw [e2]; exact h3)
  · rw [hqd] at hroot
    obtain ⟨y, hy, g, hg, fn, j, b, x', hpt, hb, hx', hr⟩ := hpr.br
    obtain ⟨_, e2⟩ := Root.binding.inj hr
    have hmach := Guards.binder_not_machine reach.1.2.2.2.2.2.2.2.2.1 hb hx'
    have e3 : x = "%spawn-result" := (Root.binding.inj hroot).2.symm
    have hm : machineName "%spawn-result" = true := by
      first
        | decide
        | rfl
        | simp [machineName]
    rw [← e2, e3, hm] at hmach
    cases hmach

/-! ## A pending step -/

theorem pending_inv (reach : R.Reached m) (hinv : HoldInv R m) {s : StrandId} {st : Strand P}
    {p : Pending} {rest : List Pending} {m₂ : Machine P} {e : List Effect}
    (hs : m.strand? s = some st) (hp : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e) :
    HoldInv R m₂ := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have due := ExitHistory.due_at reach hs 0 p rest (by simp [hp])
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      refine pend_inv reach hinv hmem (release_strands hr) rfl rfl rfl rfl ?_ ?_
      · intro it hit
        have hit' : it ∈ pend ++ rest := hit
        rcases List.mem_append.mp hit' with h | h
        · right
          intro q' w' hq'
          obtain ⟨o', r', he⟩ := release_pend hr it h
          rw [he] at hq'
          cases hq'
        · left
          rw [hp]
          exact List.mem_cons_of_mem _ h
      · intro a x hpr
        obtain ⟨o, ho⟩ := pr_ref hinv hpr
        have hne := due_release_ne reach hinv hmem due (by rw [hp]; exact List.mem_cons_self) hpr
        exact StoreSame.release_same hr ho (fun _ => hne)
  | endOfLife o recv =>
    have hrecv : recv = none := due
    subst hrecv
    cases hr : endOfLife m st.id o none with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      refine pend_inv reach hinv hmem (endOfLife_strands hr) rfl rfl rfl rfl ?_ ?_
      · intro it hit
        have hit' : it ∈ pend ++ rest := hit
        rcases List.mem_append.mp hit' with h | h
        · right
          intro q' w' hq' a x
          obtain ⟨k, o', w, he⟩ := endOfLife_pend hr it h
          rw [he] at hq'
          obtain ⟨hq1, _⟩ := Pending.release.inj hq'
          rw [← hq1]
          exact objRoot_ne
        · left
          rw [hp]
          exact List.mem_cons_of_mem _ h
      · intro a x hpr
        exact RootKept.Same.of_eq (StoreSame.endOfLife_none_store hr)
  | drop act =>
    obtain ⟨hfr, ha1, _⟩ := due
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      refine pend_inv reach hinv hmem
        (by rw [Machine.dropActivation_strands, Machine.emit_strands]) rfl rfl rfl rfl ?_ ?_
      · intro it hit
        left
        have hit' : it ∈ rest := hit
        rw [hp]
        exact List.mem_cons_of_mem _ hit'
      · intro a x hpr
        have hact : ∀ y, Root.binding a x ≠ Root.binding act y := by
          intro y heq
          obtain ⟨e1, _⟩ := Root.binding.inj heq
          obtain ⟨y0, hy0, g, hg, hga, _⟩ := hpr
          have own := (reached_inv1 reach.1 reach.2.2.1).2.2 y0 hy0 g hg
          have hid : y0.id = st.id := by
            rw [← own.1, hga, e1]
            exact ha1
          have hy := strand_eq_of_id reach hy0 hmem hid
          subst hy
          rw [hfr] at hg
          cases hg
        have s0 : RootKept.Same (.binding a x) m.store
            ((m.emit st.id (activationEnd m act)).dropActivation act).store := by
          rw [Machine.dropActivation_store, Machine.emit_store]
          exact RootKept.dropActivation_same _ _ hact
        exact s0

end Hold
end Kernel
