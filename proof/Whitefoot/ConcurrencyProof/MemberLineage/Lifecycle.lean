module

public import Whitefoot.ConcurrencyProof.MemberLineage.Locality

/-! # Accesses made outside a row

Object operations have no binding roots of their own. A release or close
can use the operand saved when it was queued. At a join each extra binding
belongs to a joined child or is the saved result destination.
-/

@[expose] public section


namespace Kernel.Lineage

variable {P : Type} {o s : StrandId} {ids : List StrandId} {N : StrandId → Prop}
  {m n : Machine P} {d p : Place} {v : Held} {w : List ObjId} {obj : ObjId}
  {ps : List Pending} {r : StrandReach} {stack : List ActId}

theorem Local.object (kind : ObjKind) (obj : ObjId) :
    Local o ⟨kind.root obj, []⟩ := by
  cases kind <;> simp [Local, ObjKind.root]

theorem Queue.append {qs : List Pending} (left : Queue o stack ps) (right : Queue o stack qs) :
    Queue o stack (ps ++ qs) :=
  fun p mem => (List.mem_append.mp mem).elim (left p) (right p)

theorem Quiet.structural (h₁ : n.strands = m.strands) (h₂ : n.origins = m.origins)
    (h₃ : n.members = m.members) (h₄ : n.store = m.store) (h₅ : n.trace = m.trace) :
    Quiet N o ids m n :=
  ⟨h₁, h₂, h₃, by rw [h₄]; exact fun h => ⟨h, rfl⟩, .same h₅⟩

theorem Quiet.change {t : Store} (post : Roots m.store → Roots t ∧ t.acts = m.store.acts) :
    Quiet N o ids m { m with store := t } :=
  ⟨rfl, rfl, rfl, post, .same rfl⟩

theorem Quiet.write (hp : Allowed o ids p) (hv : v.targets = none)
    (run : lifecycleWrite m s w p v = .ok n) : Quiet N o ids m n := by
  unfold lifecycleWrite at run
  dsimp only at run
  split at run
  · rename_i t _ put
    cases run
    refine (Quiet.change (fun h => h.put put (by
      intro u eq; cases eq; exact .value _ hv))).trans (Quiet.emit _ _ _ ?_)
    cases path : p.path <;>
      simpa [EvKind.ofWrite, RowEvent.ofWrite, path, hv, RowEvent.toEvKind, Kind] using hp
  · cases run

/-- A return or host delivery writes in order. Only values paired with
actual places reach the store, including when the host has extra input. -/
theorem Quiet.writes {st : Strand P} {ps : List Place} {vs : List Held}
    (places : ∀ q ∈ ps, Local o (st.reached q))
    (values : ∀ pair ∈ ps.zip vs, pair.2.targets = none)
    (run : writePairs m s w ((ps.map st.reached).zip vs) = .ok n) : Quiet N o [] m n := by
  induction ps generalizing m vs with
  | nil =>
    change (Except.ok m : Except String (Machine P)) = .ok n at run
    cases run
    exact .refl _
  | cons q qs ih =>
    cases vs with
    | nil =>
      change (Except.ok m : Except String (Machine P)) = .ok n at run
      cases run
      exact .refl _
    | cons x xs =>
      change writePairs m s w ((st.reached q, x) :: (qs.map st.reached).zip xs) = .ok n at run
      rw [writePairs] at run
      split at run
      · rename_i b hw
        exact (Quiet.write (.inl (places q List.mem_cons_self))
          (values (q, x) List.mem_cons_self) hw).trans
          (ih (fun p hp => places p (List.mem_cons_of_mem _ hp))
            (fun z hz => values z (List.mem_cons_of_mem _ hz)) run)
      · cases run

theorem outcomeValue {inputs : Kernel.Inputs} {key : StrandId} {k : Nat} {places : List Place}
    (values : inputs.hostValues key k places = true) :
    (inputs.hostOutcome key k).targets = none := by
  simp only [Kernel.Inputs.hostValues, Bool.and_eq_true] at values
  simpa using values.1

theorem Quiet.hostWrites {st : Strand P} {places : List Place} {inputs : Kernel.Inputs}
    {key : StrandId} {k : Nat}
    (targets : ∀ p ∈ places, Local o (st.reached p))
    (values : inputs.hostValues key k places = true)
    (run : writePairs m s w ((places.map st.reached).zip (inputs.hostWrites key k)) = .ok n) :
    Quiet N o [] m n := by
  refine Quiet.writes targets ?_ run
  intro pair mem
  simp only [Kernel.Inputs.hostValues, Bool.and_eq_true, List.all_eq_true] at values
  simpa using values.2 pair mem

theorem Quiet.createObj {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned}
    (hp : Local o p) (run : create m s w obj kind walk value p = .ok n) :
    Quiet N o [] m n := by
  unfold create at run
  dsimp only at run
  refine Quiet.trans (Quiet.trans ?_ (Quiet.emit _ _ _ ?_)) (Quiet.write (.inl hp) rfl run)
  · exact ⟨rfl, rfl, rfl, fun h =>
      ⟨h.set (by intro u eq; cases eq; exact .owned _ _), rfl⟩, .same rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · trivial
    · exact Or.inl (.object _ _)

theorem Quiet.shareObj (hp : Local o p) (run : share m s w obj p = .ok n) :
    Quiet N o [] m n := by
  unfold share at run
  split at run
  · split at run
    · refine Quiet.trans (Quiet.trans ?_ (Quiet.emit _ _ _ ?_)) (Quiet.write (.inl hp) rfl run)
      · exact .structural rfl rfl rfl rfl rfl
      · simp [Kind]
    · cases run
  · cases run

private theorem objEvent (m : Machine P) (obj : ObjId) (ob : Obj) (s : StrandId)
    (k : EvKind) (ok : Kind N o [] k) :
    Quiet N o [] m ((m.setObj obj ob).emit s [k]) :=
  Quiet.trans (n := m.setObj obj ob) (.structural rfl rfl rfl rfl rfl)
    (.emit _ _ [k] (by simpa using ok))

theorem Quiet.beginAtomic (run : beginStatement m s obj = .ok n) :
    Quiet N o [] m n := by
  unfold beginStatement at run
  split at run
  · split at run
    · cases run
      exact objEvent _ _ _ _ (.atomicBegin obj) trivial
    · cases run
  · cases run

theorem Quiet.beginAll {objs : List ObjId} (run : beginStatements m s objs = .ok n) :
    Quiet N o [] m n :=
  beginStatements_keeps (R := fun u => Quiet N o [] m u) (fun _ kept one => kept.trans (.beginAtomic one))
    (.refl m) run

theorem Quiet.handle {dest : Option Place} (safe : ∀ p, dest = some p → Local o p)
    (run : endHandle m s obj dest = .ok (n, ps)) :
    Quiet N o [] m n ∧ Queue o stack ps := by
  unfold endHandle at run
  split at run
  · cases run
  · split at run
    · cases run
    · dsimp only at run
      split at run
      · cases run
        refine ⟨objEvent _ _ _ _ (.handleEnd obj) trivial, ?_⟩
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        unfold Owed
        intro p hp
        split at hp
        · exact safe p hp
        · cases hp
      · cases run
        exact ⟨objEvent _ _ _ _ (.handleEnd obj) trivial,
          by simp [Queue]⟩

theorem Quiet.handles (run : endHandles m s w = .ok (n, ps)) :
    Quiet N o [] m n ∧ Queue o stack ps := by
  induction w generalizing m ps with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨.refl _, by simp [Queue]⟩
  | cons obj os ih =>
    rw [endHandles] at run
    split at run
    · cases run
    · rename_i u qs step
      split at run
      · cases run
      · rename_i v rs tail
        cases run
        have first := Quiet.handle (N := N) (stack := stack) (o := o) (by simp) step
        have rest := ih tail
        exact ⟨first.1.trans rest.1, first.2.append rest.2⟩

theorem Quiet.complete (run : completeStatement m s w = .ok (n, ps)) :
    Quiet N o [] m n ∧ Queue o stack ps := by
  induction w generalizing m ps with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨.refl _, by simp [Queue]⟩
  | cons obj os ih =>
    rw [completeStatement] at run
    split at run
    · cases run
    · rename_i u qs step
      split at run
      · cases run
      · rename_i v rs tail
        cases run
        have first := Quiet.handle (N := N) (stack := stack) (o := o) (by simp) step
        have rest := ih tail
        exact ⟨(.emit _ _ _ (by simp [Kind]) : Quiet N o [] m _).trans (first.1.trans rest.1),
          first.2.append rest.2⟩

theorem Quiet.closeObj (hp : Local o p) (hd : Local o d)
    (run : close m s w p d = .ok (n, ps)) :
    Quiet N o [] m n ∧ Queue o stack ps := by
  unfold close at run
  dsimp only at run
  split at run
  · rename_i obj store _ _ _ put
    have last := Quiet.handle (N := N) (stack := stack) (o := o) (by intro q eq; cases eq; exact hd) run
    refine ⟨.trans (.change (fun h => h.put put (by simp))) (.trans (.emit _ _ _ ?_) last.1),
      last.2⟩
    simp [Kind, Allowed, hp]
  all_goals cases run

private theorem rootValue {kind : ObjKind} (roots : Roots m.store)
    (get : m.store.get? ⟨kind.root obj, []⟩ = some v) : v.targets = none := by
  have h := roots.lookup (r := kind.root obj) (v := v) get
  have no : ∀ q, q ∉ v.places := by
    intro q mem
    obtain ⟨a, name, eq, _⟩ := h q mem
    cases kind <;> cases eq
  cases v with
  | owned => rfl
  | ref q => exact False.elim (no q (by simp [Held.places, Held.targets]))
  | range b es => exact False.elim (no b (by simp [Held.places, Held.support, RefSupport.places, Held.base, Held.selectors]))

theorem Quiet.life {dest : Option Place} (safe : ∀ p, dest = some p → Local o p)
    (run : endOfLife m s obj dest = .ok (n, ps)) :
    Quiet N o [] m n ∧ Queue o stack ps := by
  unfold endOfLife at run
  split at run
  · cases run
  · rename_i ob _
    split at run
    · cases run
    · dsimp only at run
      have first : Quiet N o [] m
          ((m.setObj obj { ob with live := false }).emit s [.endOfLife obj dest.isSome]) :=
        objEvent _ _ _ _ (.endOfLife obj dest.isSome) trivial
      split at run
      · split at run
        · cases run
          refine ⟨first, ?_⟩
          intro q hq
          obtain rfl := List.mem_singleton.mp hq
          exact Local.object _ _
        · cases run
      · have localDest := safe _ rfl
        split at run
        · cases run
        · split at run
          · cases run
          · rename_i state get
            split at run
            · cases run
            · rename_i t put
              cases run
              refine ⟨first.trans (.trans (.change (t := t) ?_) (.emit _ _ _ ?_)), by simp [Queue]⟩
              · intro h
                have val := rootValue (kind := ob.kind) (obj := obj) h get
                exact (h.set (r := ob.kind.root obj) (w := none) (by simp)).put put
                  (by intro v e; cases e; exact .value _ ((Held.received_targets _).trans val))
              · simp only [List.mem_cons, List.not_mem_nil, or_false]
                rintro _ (rfl | rfl)
                · exact Or.inl (.object _ _)
                · exact Or.inl localDest

theorem Quiet.releasePlace {walk : Owned → List ObjId} (hp : Local o p)
    (run : release walk m s p = .ok (n, ps)) :
    Quiet N o [] m n ∧ Queue o stack ps := by
  unfold release at run
  split at run
  · rename_i h t _ put
    have first : Quiet N o [] m (({ m with store := t } : Machine P).emit s
        [.access { kind := .consume, place := p }]) :=
      .trans (.change (fun r => r.put put (by simp))) (.emit _ _ _ (by simp [Kind, Allowed, hp]))
    cases h with
    | ref | range =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨first, by simp [Queue]⟩
    | owned v =>
      have last := Quiet.handles (N := N) (stack := stack) (o := o) run
      refine ⟨first.trans (.trans ?_ last.1), last.2⟩
      split
      · exact .refl _
      · exact .emit _ _ _ (by simp [Kind])
  · cases run

private theorem copies (x : CellPart) :
    ∀ k ∈ (ids.map fun j => ((j, 0) : ActId)).map
        (fun a => EvKind.access { kind := .read, place := x.copy a }), Kind N o ids k := by
  intro k mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  exact Or.inr ⟨j, hj, Local.copyOf _ _⟩

theorem Quiet.reduce {cl : CellPart}
    (target : Local o (cl.cell.redirectBy r.redirect))
    (run : reduceCell m s r (ids.map fun j => (j, 0)) cl = .ok n) :
    Quiet N o ids m n := by
  unfold reduceCell at run
  dsimp only at run
  split at run
  · split at run
    · split at run
      · cases run
      · refine .trans (.emit _ _ _ ?_) (.write (.inl target) rfl run)
        intro k mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact Or.inl target
        · exact copies cl _ h
    · cases run
  · split at run
    · exact .trans (.emit _ _ _ (copies cl)) (.write (.inl target) rfl run)
    · cases run
      exact .emit _ _ _ (copies cl)

theorem Quiet.reductions {i : Nat} {cells : List Cell}
    (targets : ∀ cl ∈ cells, ∀ (x : CellPart) (j : Nat), x.Of j cl → Local o (x.cell.redirectBy r.redirect))
    (run : reduceCells m s r (ids.map fun j => (j, 0)) i cells = .ok n) :
    Quiet N o ids m n := by
  refine reduceCells_keeps run (fun ks reads => .emit _ _ _ fun k mem => ?_) (fun a b x at_ h first => ?_)
  · obtain ⟨act, ha, i', rfl⟩ := reads k mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact Or.inr ⟨j, hj, Local.copy _ _⟩
  · obtain ⟨j, c, at_, of_⟩ := at_
    exact h.trans (Quiet.reduce (targets c (List.mem_of_getElem? at_) x _ of_) first)

theorem Quiet.results {js : List StrandId}
    (safe : Redirects o r.redirect) (sub : ∀ j ∈ js, j ∈ ids)
    (children : ∀ j ∈ js, ∀ st, m.strand? j = some st → Result j st)
    (run : joinResults m s r js = .ok n) : Quiet N o ids m n := by
  induction js generalizing m with
  | nil =>
    simp only [joinResults, Except.ok.injEq] at run
    cases run
    exact .refl _
  | cons j js ih =>
    rw [joinResults] at run
    have sub' : ∀ i ∈ js, i ∈ ids := fun i hi => sub i (List.mem_cons_of_mem _ hi)
    split at run
    · rename_i st get
      have res := children j List.mem_cons_self st get
      split at run
      · rename_i dest value hd hv
        split at run
        · rename_i t put
          have allowed : Allowed o ids (dest.redirectBy r.redirect) := by
            unfold Place.redirectBy
            split
            · rename_i c q eq
              exact Or.inl (safe (c, q) (List.mem_of_find?_eq_some eq))
            · exact Or.inr ⟨j, sub j List.mem_cons_self, res.1 dest hd⟩
          have first := Quiet.write (N := N) allowed (res.2 value hv) put
          exact first.trans (ih sub' (fun i hi u hu =>
            children i (List.mem_cons_of_mem _ hi) u ((first.lookup i).symm.trans hu)) run)
        · cases run
      · cases run
      · exact ih sub' (fun i hi => children i (List.mem_cons_of_mem _ hi)) run
    · exact ih sub' (fun i hi => children i (List.mem_cons_of_mem _ hi)) run

end Kernel.Lineage
