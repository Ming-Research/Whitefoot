import Whitefoot.ConcurrencyProof.MemberOtherStepsOrigins

/-! # Fresh indices at an overlap site

Both implementations issue the same indices. Only the taken case
installs strands, and only the in-order case adds frames to the starter.
-/

namespace Kernel.OtherStep

variable {P Q : Type} {J : Judges Q} {V : Views Q} {m n : Machine P}
  {s o : StrandId} {r : StrandReach} {site k : Nat} {cs : List Cell}
  {xs : List (P × List (String × Held))}

private theorem find_counts (l : List (StrandId × Counts)) {a : StrandId} (ne : a ≠ o) :
    (l.filter (·.1 != o)).find? (·.1 == a) = l.find? (·.1 == a) := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    by_cases e : h.1 = o
    · simp [e, Ne.symm ne, ih]
    · simp only [List.filter_cons, bne_iff_ne, ite_eq_left e, List.find?_cons, ih]

theorem set_same (m : Machine P) (c : Counts) {a : StrandId} (ne : a ≠ o) :
    (m.setCounts o c).counts a = m.counts a := by
  simp only [Machine.setCounts, Machine.counts, List.find?_cons, find_counts _ ne,
    show (o == a) = false by simp [Ne.symm ne]]

theorem set_self (m : Machine P) (o : StrandId) (c : Counts) :
    (m.setCounts o c).counts o = c := by simp [Machine.setCounts, Machine.counts]

theorem count_growth {c : Counts} (eq : n.origins = (m.setCounts o c).origins)
    (le : (m.counts o).started ≤ c.started) (same : n.members = m.members) :
    Growth J V m n o := by
  have g : Growth J V m (m.setCounts o c) o := by
    refine ⟨fun _ h => set_same _ _ h, ?_, fun _ _ h _ => .inl h⟩
    intro a
    by_cases h : a = o
    · subst a; rw [set_self]; exact le
    · rw [set_same _ _ h]; exact Nat.le_refl _
  exact g.trans (.sameLists eq same)

theorem issue (io : Issued m o)
    (eq : n.origins = (m.setCounts o { m.counts o with started := (m.counts o).started + 1 }).origins)
    (keys : ∀ y k, (y, k) ∈ n.members → k.taken = true → (y, k) ∈ m.members ∨
      y = o ++ [(m.counts o).started] ∧ ((V k.origin k.site).member k.index).mayWait = false) :
    Growth J V m n o ∧ Issued n (o ++ [(m.counts o).started]) := by
  let t := { n with members := m.members }
  have g : Growth J V m t o := count_growth eq (Nat.le_succ _) rfl
  have h : Issued n (o ++ [(m.counts o).started]) := by
    intro a i p
    rcases snoc p with pre | e
    · exact g.issued io a i pre
    obtain ⟨rfl, rfl⟩ := snoc_eq e
    change _ < (t.counts a).started
    have ec : t.counts a = (m.setCounts a { m.counts a with started := (m.counts a).started + 1 }).counts a :=
      congrArg (fun l => ((l.find? (fun z : StrandId × Counts => z.1 == a)).map Prod.snd).getD ({} : Counts)) eq
    rw [ec, set_self]
    exact Nat.lt_succ_self _
  refine ⟨⟨g.same, g.more, ?_⟩, h⟩
  intro y key hk tk
  rcases keys y key hk tk with old | ⟨rfl, good⟩
  · exact .inl old
  · exact .inr ⟨fresh _ _, h, good⟩

def Spawned (n : Machine P) (o : StrandId) (r : StrandReach) (ids : List StrandId)
    (a : Strand P) : Prop :=
  a.id ∈ ids ∧ (∃ i, a.id = o ++ [i]) ∧ Issued n a.id ∧
  (∀ f ∈ a.frames, f.origin = a.id) ∧ a.within = r.holding ∧ a.pending = []

structure Batch (J : Judges Q) (V : Views Q) (m n : Machine P) (o : StrandId)
    (r : StrandReach) (ids : List StrandId) : Prop where
  growth : Growth J V m n o
  objects : n.objects = m.objects
  strands : ∃ added, n.strands = m.strands ++ added ∧ ∀ a ∈ added, Spawned n o r ids a

theorem start_batch {ids : List StrandId} (io : Issued m o)
    (ok : ∀ i, i < xs.length → ((V o site).member (k+i)).mayWait = false)
    (h : startMembers m s o site cs r k xs = (n, ids)) : Batch J V m n o r ids := by
  induction xs generalizing m k ids with
  | nil =>
    simp [startMembers] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.sameLists rfl rfl, rfl, [], by simp⟩
  | cons x xs ih =>
    obtain ⟨pt, args⟩ := x
    let c := m.counts o
    let child := o ++ [c.started]
    let act : ActId := (child, 0)
    let numbered := (List.range cs.length).zip cs
    let initial : List (String × Held) := numbered.filterMap fun (i, cl) =>
      cl.family.initialCopy.map fun h => (copyName i, h)
    let a : Strand P :=
      { id := child, frames := [{ point := pt, act, origin := child }], member := true,
        starter := s, redirect := (numbered.map fun (i, cl) => (cl.cell, copyPlace act i)) ++ r.redirect,
        within := r.holding, withinReadOnly := r.readOnly }
    let t : Machine P :=
      { m with store := bindArgs m.store act (args ++ initial), strands := m.strands ++ [a],
               members := m.members ++ [(child, { origin := o, site, index := k, taken := true })] }
    let base := t.setCounts o { c with started := c.started + 1 }
    let es := EvKind.start child :: bindEvents act args
    let u := base.emit s es
    have q := quiet_emit base s es
    have add : Growth J V m u o ∧ Issued u child := by
      refine issue io q.origins ?_
      intro y key mem taken
      rw [show u.members = _ from q.members] at mem
      change (y, key) ∈ m.members ++ [_] at mem
      rcases List.mem_append.mp mem with old | one
      · exact .inl old
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp one)
        exact .inr ⟨rfl, by simpa using ok 0 (by simp)⟩
    rw [startMembers] at h
    change (let p := startMembers u s o site cs r (k+1) xs
            (p.1, child :: p.2)) = (n, ids) at h
    cases e : startMembers u s o site cs r (k+1) xs with
    | mk last rest =>
      rw [e] at h
      cases h
      have tail := ih (k := k+1) (add.1.issued io) (fun i hi => by
        rw [show k + 1 + i = k + (i+1) by omega]
        exact ok _ (by simp; omega)) e
      obtain ⟨more, hs, formed⟩ := tail.strands
      refine ⟨add.1.trans tail.growth, tail.objects.trans ?_, a :: more, ?_, ?_⟩
      · change (base.emit s es).objects = m.objects
        unfold Machine.emit; split <;> rfl
      · rw [hs, show u.strands = m.strands ++ [a] from q.strands]
        simp
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | old
        · exact ⟨List.mem_cons_self, ⟨_, rfl⟩, tail.growth.issued add.2,
            by simp [a], rfl, rfl⟩
        · obtain ⟨hm, rest⟩ := formed b old
          exact ⟨List.mem_cons_of_mem _ hm, rest⟩

theorem order_batch {fs : List (Frame P)} (io : Issued m o)
    (seen : ∀ y, Taken m y → Issued m y)
    (h : inOrderMembers m o site k xs = (n, fs)) :
    Growth J V m n o ∧ n.strands = m.strands ∧ n.objects = m.objects ∧
      ∀ f ∈ fs, Issued n f.origin ∧ (∃ i, f.origin = o ++ [i]) ∧ ¬ Taken n f.origin := by
  induction xs generalizing m k fs with
  | nil =>
    simp [inOrderMembers] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.sameLists rfl rfl, rfl, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨pt, args⟩ := x
    let c := m.counts o
    let child := o ++ [c.started]
    let act : ActId := (child, 0)
    let u :=
      ({ m with store := bindArgs m.store act args,
                members := m.members ++ [(child, { origin := o, site, index := k, taken := false })] } :
        Machine P).setCounts o { c with started := c.started + 1 }
    have add : Growth J V m u o ∧ Issued u child := by
      refine issue io rfl ?_
      intro y key mem taken
      simp [u, Machine.setCounts] at mem
      rcases mem with old | ⟨_, rfl⟩
      · exact .inl old
      · contradiction
    rw [inOrderMembers] at h
    change (let p := inOrderMembers u o site (k+1) xs
            (p.1, { point := pt, act, origin := child } :: p.2)) = (n, fs) at h
    cases e : inOrderMembers u o site (k+1) xs with
    | mk last rest =>
      rw [e] at h
      cases h
      have issued : ∀ y, Taken u y → Issued u y := by
        rintro y ⟨key, mem, taken⟩
        rcases add.1.keys y key mem taken with old | more
        · exact add.1.issued (seen y ⟨key, old, taken⟩)
        · exact more.2.1
      obtain ⟨g, hs, ho, hfs⟩ := ih (add.1.issued io) issued e
      refine ⟨add.1.trans g, hs, ho, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | mem
      · refine ⟨g.issued add.2, ⟨_, rfl⟩, fun new => ?_⟩
        obtain ⟨key, mem, taken⟩ := g.old add.2 new
        simp [u, Machine.setCounts] at mem
        rcases mem with old | rfl
        · exact fresh m o (seen _ ⟨key, old, taken⟩)
        · contradiction
      · exact hfs _ mem

end Kernel.OtherStep
