module

public import Whitefoot.OwnProofs.ExitHoldBase
public import Whitefoot.OwnProofs.ExitStoreSame
public import Whitefoot.OwnProofs.ExitPending
public import Whitefoot.OwnProofs.ExitControlSame

/-!
# A step a strand owes keeps the invariant of holding (#1584)

A strand with pending work takes its first entry before any row: a release of
a place, an end of life, or the end of an activation. No such step writes the
root of a statement's binding that holds a reference: an object's place is no
binding, the places a scope exit queues are bindings that no statement binds
(`PNs`), a discarded result's place is a machine name, the end of life of
an object gives its state to no receiver or to a close's binding, and the activation a drop ends has
no frame left. The work the step adds is the end of an object's handles, which
queues only objects' ends of life and releases of their roots.
-/

@[expose] public section


namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The work the ends of handles queue -/

theorem endHandle_pend {m m' : Machine P} {s : StrandId} {o : ObjId} {recv : Option Place}
    {pend : List Pending} (h : endHandle m s o recv = .ok (m', pend)) :
    ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r := by
  simp only [endHandle] at h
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
        · exact endHandles_pend os _ _ q h2 it hq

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
        · exact completeStatement_pend os _ _ q h2 it hq

/-- An end of life queues only the release of its object's root. -/
theorem endOfLife_pend {m m' : Machine P} {s : StrandId} {o : ObjId} {recv : Option Place}
    {pend : List Pending} (h : endOfLife m s o recv = .ok (m', pend)) :
    ∀ it ∈ pend, ∃ (k : ObjKind) (o' : ObjId) (w : Owned → List ObjId),
      it = Pending.release ⟨k.root o', []⟩ w := by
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

omit [Code C P] [DecidableEq Ty] in
/-- A step that replaces a strand by one of the same frames, holding and mode, queuing work
that is no release of a binding of a statement, and keeps the roots of open and awaited
bindings, keeps the invariant. -/
theorem pend_inv (hinv : HoldInv R m) {st st' : Strand P} {m₃ : Machine P}
    (hmem : st ∈ m.strands) (hm₃ : m₃.strands = m.strands) (hid : st'.id = st.id)
    (hf : st'.frames = st.frames) (hh : st'.holding = st.holding) (hm : st'.mode = st.mode)
    (hpend : ∀ it ∈ st'.pending, it ∈ st.pending ∨
      ∀ q w, it = Pending.release q w → ∀ a x, q.root ≠ .binding a x)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₃.store) :
    HoldInv R (m₃.setStrand st') :=
  keep_inv hinv hmem (by rw [setStrand_strands, hm₃]) hid hf hh
    (fun o hd seen next h => ⟨seen, hm.symm.trans h⟩) (fun ids next h => hm.symm.trans h) hpend same

/-! ## What the head of the queue can be -/

/-- No place a strand owes a release of is the root of an open or awaited binding. -/
theorem due_release_ne {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (hinv : HoldInv R m) {st : Strand P}
    (hmem : st ∈ m.strands) {q : Place} {w : Owned → List ObjId} {tail : List Pending}
    (hd : ExitHistory.DueHead R st.id st.frames (.release q w) tail)
    (hq : Pending.release q w ∈ st.pending) {a : ActId} {x : String} (hpr : Pr R m a x) :
    q.root ≠ .binding a x := by
  intro hroot
  rcases hd with ⟨k, o, hqo⟩ | ⟨f, callers, hfr, hb⟩ | ⟨a', hfr, ha1, hqd, ht⟩ |
      ⟨a', x', left, own', root, _⟩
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
    obtain ⟨g, b, x', ⟨y, hy, hg, fn, j, hpt, hb, hx'⟩, hr⟩ := hpr.br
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
  · obtain ⟨y, hy, g, hg, hga, _⟩ := hpr
    obtain rfl : a' = a := (Root.binding.inj (root.symm.trans hroot)).1
    have same : y.id = st.id := by
      rw [← ((reached_inv1 reach.1 reach.2.2.1).2 y hy g hg).1, hga]
      exact own'
    obtain rfl := strand_eq_of_id reach hy hmem same
    exact left.ne g hg hga

/-! ## A pending step -/

theorem pending_inv {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m) {s : StrandId} {st : Strand P}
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
      refine pend_inv hinv hmem (release_strands hr) rfl rfl rfl rfl ?_ ?_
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
        have hne := due_release_ne reach hinv hmem due (by rw [hp]; exact List.mem_cons_self) hpr
        exact StoreSame.release_same hr (.other hne)
  | endOfLife o recv =>
    have due : lifeReceiver R st.frames recv rest := due
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      refine pend_inv hinv hmem (endOfLife_strands hr) rfl rfl rfl rfl ?_ ?_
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
        refine StoreSame.endOfLife_binding hr fun d eq root => ?_
        rcases due with none_ | ⟨f, callers, d', eq', stack, _, x', _, _, fn, j, b, rfl, point, body, _, _, binder, _⟩
        · rw [eq] at none_
          cases none_
        · obtain rfl := Option.some.inj (eq.symm.trans eq')
          obtain ⟨e1, e2⟩ := Root.binding.inj root
          obtain ⟨fn', j', b', hn', hb', hx'⟩ : ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧
              R.prog[fn]? = some b ∧ x ∈ b.atomicBinders := by
            rcases pr_frame reach hpr hmem (by rw [stack]; exact List.mem_cons_self) e1 with ho | ⟨_, _, _, hbg⟩
            · exact ho.binder
            · exact hbg.binder
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans hn'))
          obtain rfl := Option.some.inj (body.symm.trans hb')
          exact binder (e2 ▸ hx')
  | drop act =>
    obtain ⟨hfr, ha1, _⟩ := due
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      refine pend_inv hinv hmem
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
          have own := (reached_inv1 reach.1 reach.2.2.1).2 y0 hy0 g hg
          have hid : y0.id = st.id := by
            rw [← own.1, hga, e1]
            exact ha1
          have hy := strand_eq_of_id reach hy0 hmem hid
          subst hy
          exact ExitFacts.finished_ne hfr g hg (hga.trans e1)
        have s0 : RootKept.Same (.binding a x) m.store
            ((m.emit st.id (activationEnd m act)).dropActivation act).store := by
          rw [Machine.dropActivation_store, Machine.emit_store]
          exact RootKept.dropActivation_same _ _ hact
        exact s0

end Hold
end Kernel
