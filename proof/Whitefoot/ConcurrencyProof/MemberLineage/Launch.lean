module

public import Whitefoot.ConcurrencyProof.MemberLineage.Origins

/-! # Allocation of member origins

Both choices at a site reserve a consecutive interval of the launching
origin's child numbers. The taken choice starts a strand per child. The
in-order choice pushes a frame per child onto the executing strand.
-/

@[expose] public section


namespace Kernel.Lineage

variable {P : Type} {o x : StrandId} {m n u : Machine P} {N : StrandId → Prop}
  {base len site k : Nat} {taken : Bool}

theorem countsSet (m : Machine P) (o : StrandId) (c : Counts) (x : StrandId) :
    (m.setCounts o c).counts x = if x = o then c else m.counts x := by
  by_cases eq : x = o
  · subst x; simp [Machine.setCounts, Machine.counts]
  have filter : ∀ l : List (StrandId × Counts),
      (l.filter (·.1 != o)).find? (·.1 == x) = l.find? (·.1 == x) := by
    intro l
    induction l with
    | nil => rfl
    | cons d ds ih =>
      by_cases h : d.1 = o
      · have miss : (d.1 == x) = false := by simp [h, Ne.symm eq]
        have drop : (d.1 != o) = false := by simp [h]
        rw [List.filter_cons, ite_eq_right (by simp [drop])]
        rw [List.find?_cons, miss]
        exact ih
      · have keep : (d.1 != o) = true := by simp [h]
        rw [List.filter_cons, ite_eq_left keep]
        simp only [List.find?_cons, ih]
  simp [Machine.setCounts, Machine.counts, eq, Ne.symm eq, filter]

def Recorded (o : StrandId) (base len site k : Nat) (taken : Bool)
    (d : StrandId × MemberKey) : Prop :=
  ∃ j, j < len ∧ d = (o ++ [base + j], ⟨o, site, k+j, taken⟩)

theorem Recorded.cons {d : StrandId × MemberKey} :
    Recorded o base (len+1) site k taken d ↔
      d = (o ++ [base], ⟨o, site, k, taken⟩) ∨ Recorded o (base+1) len site (k+1) taken d := by
  constructor
  · rintro ⟨_ | j, h, eq⟩
    · exact .inl eq
    · exact .inr ⟨j, by omega, by rw [eq, show base + j.succ = base+1+j by omega,
        show k + j.succ = k+1+j by omega]⟩
  · rintro (rfl | ⟨j, h, rfl⟩)
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · exact ⟨j+1, by omega, by rw [show base + (j+1) = base+1+j by omega,
        show k + (j+1) = k+1+j by omega]⟩

structure Allocation (N : StrandId → Prop) (o : StrandId) (len site k : Nat) (taken : Bool)
    (m n : Machine P) : Prop where
  roots : Roots n.store
  trace : Trace N o [] m n
  acts : ∀ a, a ∈ n.store.acts ↔ a ∈ m.store.acts ∨
    (a.2 = 0 ∧ Fresh o (m.counts o).started len a.1)
  records : ∀ d, d ∈ n.members ↔ d ∈ m.members ∨
    Recorded o (m.counts o).started len site k taken d
  numbers : ∀ x, (n.counts x).acts = (m.counts x).acts
  started : ∀ x, (n.counts x).started =
    (m.counts x).started + (if x = o then len else 0)

theorem Allocation.nil (roots : Roots m.store) : Allocation N o 0 site k taken m m :=
  ⟨roots, .same rfl, by simp [Fresh], by simp [Recorded], fun _ => rfl, by simp⟩

theorem Allocation.cons
    (trace : Trace N o [] m u)
    (acts : u.store.acts = (o ++ [(m.counts o).started], 0) :: m.store.acts)
    (mem : u.members = m.members ++
      [(o ++ [(m.counts o).started], ⟨o, site, k, taken⟩)])
    (orig : u.origins = (m.setCounts o { m.counts o with started := (m.counts o).started + 1 }).origins)
    (rest : Allocation N o len site (k+1) taken u n) :
    Allocation N o (len+1) site k taken m n := by
  have count : ∀ x, u.counts x = if x = o then
      { m.counts o with started := (m.counts o).started + 1 } else m.counts x := by
    intro x
    rw [← countsSet]
    simp only [Machine.counts, orig]
  have next : (u.counts o).started = (m.counts o).started + 1 := by simp [count]
  refine ⟨rest.roots, trace.trans rest.trace, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, i⟩
    rw [rest.acts, next, acts, Fresh.cons]
    simp only [List.mem_cons, Prod.mk.injEq]
    grind
  · intro d
    rw [rest.records, next, mem, Recorded.cons]
    simp [or_assoc]
  · intro x
    rw [rest.numbers, count]
    split <;> simp_all only
  · intro x
    rw [rest.started, count]
    by_cases eq : x = o
    · subst x; simp; omega
    · simp [eq]

def copies (id : StrandId) (cells : List Cell) : List (CellPlaces × Place) :=
  ((List.range cells.length).zip cells).map fun (i, cl) => (cl.places, copyPlace (id, 0) i)

theorem copies_local (id : StrandId) (cells : List Cell) : Redirects id (copies id cells) := by
  intro d hd
  obtain ⟨⟨i, cl⟩, _, rfl⟩ := List.mem_map.mp hd
  exact .copy _ _

theorem copy_mem {cells : List Cell} {i : Nat} {cl : Cell}
    (id : StrandId) (h : cells[i]? = some cl) :
    (cl.places, copyPlace (id, 0) i) ∈ copies id cells := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have bound : i < ((List.range cells.length).zip cells).length := by simpa
  have mem := List.getElem_mem bound
  apply List.mem_map.mpr
  exact ⟨_, mem, by simp [List.getElem_zip]⟩

def New (s : StrandId) (cells : List Cell) (r : StrandReach) (st : Strand P) : Prop :=
  ∃ pt, st = {
    id := st.id, frames := [{point := pt, act := (st.id, 0), origin := st.id}],
    member := true, starter := s, redirect := copies st.id cells ++ r.redirect,
    within := r.holding, withinReadOnly := r.readOnly }

def Inputs (o : StrandId) (entries : List (P × List (String × Held))) : Prop :=
  ∀ e ∈ entries, Args o e.2

theorem bindKinds (a : ActId) (args : List (String × Held)) (ok : Args a.1 args)
    (near : a.1 = o ∨ (∃ i, a.1 = o ++ [i]) ∧ N a.1) :
    ∀ k ∈ bindEvents a args, Kind N o [] k := by
  intro k hk
  obtain ⟨⟨name, v⟩, passed, eq⟩ := List.mem_filterMap.mp hk
  simp only [Option.map_eq_some_iff] at eq
  obtain ⟨ts, targets, rfl⟩ := eq
  intro b other eq
  cases eq
  refine ⟨near, fun p hp => ok _ passed p ?_⟩
  show p ∈ v.targets.getD [] ++ v.support.places
  rw [targets]
  exact hp

def Children (o : StrandId) (base len : Nat) (s : StrandId) (cells : List Cell)
    (r : StrandReach) (m n : Machine P) (ids : List StrandId) : Prop :=
  (∀ x, x ∈ ids ↔ Fresh o base len x) ∧
  ∃ extra, n.strands = m.strands ++ extra ∧
    (∀ t ∈ extra, Fresh o base len t.id ∧ New s cells r t) ∧
    (∀ x, Fresh o base len x → ∃ t ∈ extra, t.id = x)

private theorem copyArgs (o : StrandId) (cells : List Cell) :
    Args o (((List.range cells.length).zip cells).filterMap fun (i, cl) =>
      cl.initialCopy.map fun h => (copyName i, h)) := by
  intro d hd
  obtain ⟨⟨i, cl⟩, _, eq⟩ := List.mem_filterMap.mp hd
  simp only [Option.map_eq_some_iff] at eq
  obtain ⟨h, hh, rfl⟩ := eq
  obtain ⟨v, rfl⟩ := Cell.initial_owned hh
  simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]

theorem startBatch {s : StrandId} {cells : List Cell} {r : StrandReach}
    {entries : List (P × List (String × Held))} {ids : List StrandId}
    (roots : Roots m.store) (args : Inputs o entries)
    (anew : ∀ x, Fresh o (m.counts o).started entries.length x → N x)
    (run : startMembers m s o site cells r k entries = (n, ids)) :
    Allocation N o entries.length site k true m n ∧
    Children o (m.counts o).started entries.length s cells r m n ids := by
  induction entries generalizing m k ids with
  | nil =>
    simp only [startMembers, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨.nil roots, by simp [Fresh], [], by simp, by simp, by simp [Fresh]⟩
  | cons e es ih =>
    obtain ⟨pt, vs⟩ := e
    let x := o ++ [(m.counts o).started]
    let init := ((List.range cells.length).zip cells).filterMap fun (i, cl) =>
      cl.initialCopy.map fun h => (copyName i, h)
    let t : Strand P := {
      id := x, frames := [{point := pt, act := (x, 0), origin := x}],
      member := true, starter := s, redirect := copies x cells ++ r.redirect,
      within := r.holding, withinReadOnly := r.readOnly }
    let before : Machine P := { m with
      store := bindArgs m.store (x, 0) (vs ++ init),
      strands := m.strands ++ [t], members := m.members ++ [(x, ⟨o, site, k, true⟩)] }
    let counted := before.setCounts o { m.counts o with started := (m.counts o).started + 1 }
    let u := counted.emit s (.start x :: bindEvents (x, 0) vs)
    change (let (v, js) := startMembers u s o site cells r (k+1) es; (v, x :: js)) = (n, ids) at run
    cases next : startMembers u s o site cells r (k+1) es with
    | mk v js =>
      rw [next] at run
      simp only [Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      have ok : Args x (vs ++ init) := by
        intro d mem
        exact (List.mem_append.mp mem).elim
          ((args _ List.mem_cons_self).extend (show o <+: x from ⟨_, rfl⟩) d)
          (copyArgs x cells d)
      have initStore := bind (a := (x, 0)) roots ok
      have q : Quiet N o [] counted u := by
        refine .emit _ _ _ ?_
        intro k hk
        rcases List.mem_cons.mp hk with rfl | tail
        · exact ⟨⟨_, rfl⟩, anew x .first⟩
        · exact bindKinds _ _ (fun d hd => ok d (List.mem_append_left _ hd)) (.inr ⟨⟨_, rfl⟩, anew x .first⟩) k tail
      have ns : (u.counts o).started = (m.counts o).started + 1 := by
        rw [q.count]
        simp [counted, countsSet]
      obtain ⟨alloc, mem, extra, eq, all, present⟩ :=
        ih (k := k+1) (q.store initStore.1).1
          (fun e he => args e (List.mem_cons_of_mem _ he))
          (fun y hy => anew y (Fresh.cons.mpr (.inr (by rw [ns] at hy; exact hy)))) next
      rw [ns] at mem all present
      refine ⟨Allocation.cons (Trace.trans (.same rfl) q.trace)
        ((q.store initStore.1).2.trans initStore.2) q.members q.origins alloc, ?_,
        t :: extra, ?_, ?_, ?_⟩
      · intro y
        rw [List.mem_cons, mem, List.length_cons, Fresh.cons]
      · rw [eq, q.strands]
        change (m.strands ++ [t]) ++ extra = _
        rw [List.append_assoc]; rfl
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | tail
        · exact ⟨.first, pt, rfl⟩
        · exact ⟨Fresh.cons.mpr (.inr (all b tail).1), (all b tail).2⟩
      · intro y hy
        rcases Fresh.cons.mp hy with rfl | later
        · exact ⟨t, List.mem_cons_self, rfl⟩
        · obtain ⟨b, hb, eq⟩ := present _ later
          exact ⟨b, List.mem_cons_of_mem _ hb, eq⟩

def First (f : Frame P) : Prop :=
  f.act = (f.origin, 0) ∧ f.dests = [] ∧ f.children = []

theorem orderBatch {entries : List (P × List (String × Held))} {fs : List (Frame P)}
    (roots : Roots m.store) (args : Inputs o entries)
    (run : inOrderMembers m o site k entries = (n, fs)) :
    Allocation N o entries.length site k false m n ∧ n.strands = m.strands ∧
    (fs.map Frame.act).Nodup ∧ ∀ f ∈ fs, First f ∧ Fresh o (m.counts o).started entries.length f.origin := by
  induction entries generalizing m k fs with
  | nil =>
    simp only [inOrderMembers, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨.nil roots, rfl, by simp, by simp⟩
  | cons e es ih =>
    obtain ⟨pt, vs⟩ := e
    let x := o ++ [(m.counts o).started]
    let f : Frame P := {point := pt, act := (x, 0), origin := x}
    let u := ({ m with
      store := bindArgs m.store (x, 0) vs,
      members := m.members ++ [(x, ⟨o, site, k, false⟩)] } : Machine P).setCounts o
      { m.counts o with started := (m.counts o).started + 1 }
    change (let (v, gs) := inOrderMembers u o site (k+1) es; (v, f :: gs)) = (n, fs) at run
    cases next : inOrderMembers u o site (k+1) es with
    | mk v gs =>
      rw [next] at run
      simp only [Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      have initStore := bind (a := (x, 0)) roots
        ((args _ List.mem_cons_self).extend (show o <+: x from ⟨_, rfl⟩))
      obtain ⟨alloc, same, nd, all⟩ := ih (k := k+1) (m := u) initStore.1
        (fun e he => args e (List.mem_cons_of_mem _ he)) next
      have ns : (u.counts o).started = (m.counts o).started + 1 := by simp [u, countsSet]
      rw [ns] at all
      refine ⟨Allocation.cons (u := u) (.same rfl) initStore.2 rfl rfl alloc, same, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, nd⟩
        intro mem
        obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
        have act := (all g hg).1.1
        rw [act] at eq
        exact (all g hg).2.later (congrArg Prod.fst eq)
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | tail
        · exact ⟨⟨rfl, rfl, rfl⟩, .first⟩
        · exact ⟨(all g tail).1, Fresh.cons.mpr (.inr (all g tail).2)⟩

end Kernel.Lineage
