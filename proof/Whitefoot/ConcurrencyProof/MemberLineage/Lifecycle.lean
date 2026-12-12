import Whitefoot.ConcurrencyProof.MemberLineage.Locality

/-! # Accesses made outside a row

Object operations have no binding roots of their own. A release or close
can use the operand saved when it was queued. At a join each extra binding
belongs to a joined child or is the saved result destination.
-/

namespace Kernel.Lineage

variable {P : Type} {o s : StrandId} {ids : List StrandId}
  {m n : Machine P} {d p : Place} {v : Held} {w : List ObjId} {obj : ObjId}
  {ps : List Pending} {r : StrandReach}

theorem Local.object (kind : ObjKind) (obj : ObjId) :
    Local o ⟨kind.root obj, []⟩ := by
  cases kind <;> simp [Local, ObjKind.root]

def Owed (o : StrandId) : Pending → Prop
  | .release p _ => Local o p
  | .endOfLife _ dest => ∀ p, dest = some p → Local o p

def Queue (o : StrandId) (ps : List Pending) : Prop :=
  ∀ p ∈ ps, Owed o p

theorem Queue.append {qs : List Pending} (left : Queue o ps) (right : Queue o qs) :
    Queue o (ps ++ qs) :=
  fun p mem => (List.mem_append.mp mem).elim (left p) (right p)

theorem Quiet.structural (h₁ : n.strands = m.strands) (h₂ : n.origins = m.origins)
    (h₃ : n.members = m.members) (h₄ : n.store = m.store) (h₅ : n.trace = m.trace) :
    Quiet o ids m n :=
  ⟨h₁, h₂, h₃, by rw [h₄]; exact fun h => ⟨h, rfl⟩, .same h₅⟩

theorem Quiet.change {t : Store} (post : Roots m.store → Roots t ∧ t.acts = m.store.acts) :
    Quiet o ids m { m with store := t } :=
  ⟨rfl, rfl, rfl, post, .same rfl⟩

theorem Quiet.write (hp : Allowed o ids p) (hv : v.targets = none)
    (run : lifecycleWrite m s w p v = .ok n) : Quiet o ids m n := by
  unfold lifecycleWrite at run
  split at run
  · rename_i t _ put
    cases run
    refine (Quiet.change (fun h => h.put put (by
      intro u eq; cases eq; exact .value _ hv))).trans (Quiet.emit _ _ _ ?_)
    simpa [EvKind.ofWrite, RowEvent.ofWrite, hv, RowEvent.toEvKind, Kind] using hp
  · cases run

theorem Quiet.createObj {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned}
    (hp : Local o p) (run : create m s w obj kind walk value p = .ok n) :
    Quiet o [] m n := by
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
    Quiet o [] m n := by
  unfold share at run
  split at run
  · split at run
    · refine Quiet.trans (Quiet.trans ?_ (Quiet.emit _ _ _ ?_)) (Quiet.write (.inl hp) rfl run)
      · exact .structural rfl rfl rfl rfl rfl
      · simp [Kind]
    · cases run
  · cases run

theorem Quiet.beginAtomic (run : beginStatement m s obj = .ok n) :
    Quiet o [] m n := by
  unfold beginStatement at run
  split at run
  · split at run
    · cases run
      exact Quiet.trans (.structural rfl rfl rfl rfl rfl) (.emit _ _ _ (by simp [Kind]))
    · cases run
  · cases run

theorem Quiet.handle {dest : Option Place} (safe : ∀ p, dest = some p → Local o p)
    (run : endHandle m s obj dest = .ok (n, ps)) :
    Quiet o [] m n ∧ Queue o ps := by
  unfold endHandle at run
  split at run
  · cases run
  · split at run
    · cases run
    · dsimp only at run
      split at run
      · cases run
        refine ⟨.trans (.structural rfl rfl rfl rfl rfl) (.emit _ _ _ (by simp [Kind])), ?_⟩
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        unfold Owed
        split
        · exact safe
        · simp
      · cases run
        exact ⟨.trans (.structural rfl rfl rfl rfl rfl) (.emit _ _ _ (by simp [Kind])),
          by simp [Queue]⟩

theorem Quiet.handles (run : endHandles m s w = .ok (n, ps)) :
    Quiet o [] m n ∧ Queue o ps := by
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
        have first := Quiet.handle (o := o) (by simp) step
        have rest := ih tail
        exact ⟨first.1.trans rest.1, first.2.append rest.2⟩

theorem Quiet.complete (run : completeStatement m s w = .ok (n, ps)) :
    Quiet o [] m n ∧ Queue o ps := by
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
        have first := Quiet.handle (o := o) (by simp) step
        have rest := ih tail
        exact ⟨(.emit _ _ _ (by simp [Kind]) : Quiet o [] m _).trans (first.1.trans rest.1),
          first.2.append rest.2⟩

theorem Quiet.closeObj (hp : Local o p) (hd : Local o d)
    (run : close m s w p d = .ok (n, ps)) :
    Quiet o [] m n ∧ Queue o ps := by
  unfold close at run
  dsimp only at run
  split at run
  · rename_i obj store _ _ _ put
    have last := Quiet.handle (o := o) (by intro q eq; cases eq; exact hd) run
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
  | range b es => exact False.elim (no b (by simp [Held.places, Held.base]))

theorem Quiet.life {dest : Option Place} (safe : ∀ p, dest = some p → Local o p)
    (run : endOfLife m s obj dest = .ok (n, ps)) :
    Quiet o [] m n ∧ Queue o ps := by
  unfold endOfLife at run
  split at run
  · cases run
  · rename_i ob _
    split at run
    · cases run
    · dsimp only at run
      have first : Quiet o [] m
          ((m.setObj obj { ob with live := false }).emit s [.endOfLife obj dest.isSome]) :=
        .trans (.structural rfl rfl rfl rfl rfl) (.emit _ _ _ (by simp [Kind]))
      split at run
      · split at run
        · cases run
        · cases run
          refine ⟨first, ?_⟩
          intro q hq
          obtain rfl := List.mem_singleton.mp hq
          exact Local.object _ _
      · rename_i q eq
        have localDest := safe q eq
        split at run
        · cases run
        · split at run
          · cases run
          · rename_i state get
            split at run
            · cases run
            · rename_i t put
              cases run
              refine ⟨first.trans (.trans (.change ?_) (.emit _ _ _ ?_)), by simp [Queue]⟩
              · intro h
                have val := rootValue (kind := ob.kind) (obj := obj) h get
                exact (h.set (r := ob.kind.root obj) (w := none) (by simp)).put put
                  (by intro v e; cases e; exact .value _ val)
              · simp only [List.mem_cons, List.not_mem_nil, or_false]
                rintro _ (rfl | rfl)
                · exact Or.inl (.object _ _)
                · exact Or.inl localDest

theorem Quiet.releasePlace {walk : Owned → List ObjId} (hp : Local o p)
    (run : release walk m s p = .ok (n, ps)) :
    Quiet o [] m n ∧ Queue o ps := by
  unfold release at run
  split at run
  · rename_i h t _ put
    have first : Quiet o [] m (({ m with store := t } : Machine P).emit s
        [.access { kind := .consume, place := p }]) :=
      .trans (.change (fun r => r.put put (by simp))) (.emit _ _ _ (by simp [Kind, Allowed, hp]))
    cases h with
    | ref | range =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨first, by simp [Queue]⟩
    | owned v =>
      have last := Quiet.handles (o := o) run
      refine ⟨first.trans (.trans ?_ last.1), last.2⟩
      split
      · exact .refl _
      · exact .emit _ _ _ (by simp [Kind])
  · cases run

private theorem copies (i : Nat) :
    ∀ k ∈ (ids.map fun j => ((j, 0) : ActId)).map
        (fun a => EvKind.access { kind := .read, place := copyPlace a i }), Kind o ids k := by
  intro k mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  exact Or.inr ⟨j, hj, Local.copy _ _⟩

theorem Quiet.reduce {i : Nat} {cl : Cell}
    (target : Local o (cl.cell.redirectBy r.redirect))
    (run : reduceCell m s r (ids.map fun j => (j, 0)) i cl = .ok n) :
    Quiet o ids m n := by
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
        · exact copies i _ h
    · cases run
  · split at run
    · exact .trans (.emit _ _ _ (copies i)) (.write (.inl target) rfl run)
    · cases run
      exact .emit _ _ _ (copies i)

theorem Quiet.reductions {i : Nat} {cells : List Cell}
    (targets : ∀ cl ∈ cells, Local o (cl.cell.redirectBy r.redirect))
    (run : reduceCells m s r (ids.map fun j => (j, 0)) i cells = .ok n) :
    Quiet o ids m n := by
  induction cells generalizing m i with
  | nil =>
    simp only [reduceCells, Except.ok.injEq] at run
    cases run
    exact .refl _
  | cons cl cells ih =>
    rw [reduceCells] at run
    split at run
    · rename_i t first
      exact (Quiet.reduce (targets cl List.mem_cons_self) first).trans
        (ih (fun c hc => targets c (List.mem_cons_of_mem _ hc)) run)
    · cases run

def Result (id : StrandId) (st : Strand P) : Prop :=
  (∀ d, st.resultTo = some d → Local id d) ∧
  (∀ v, st.result = some v → v.targets = none)

theorem Quiet.results {js : List StrandId}
    (safe : Redirects o r.redirect) (sub : ∀ j ∈ js, j ∈ ids)
    (children : ∀ j ∈ js, ∀ st, m.strand? j = some st → Result j st)
    (run : joinResults m s r js = .ok n) : Quiet o ids m n := by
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
          have first := Quiet.write allowed (res.2 value hv) put
          exact first.trans (ih sub' (fun i hi u hu =>
            children i (List.mem_cons_of_mem _ hi) u ((first.lookup i).symm.trans hu)) run)
        · cases run
      · cases run
      · exact ih sub' (fun i hi => children i (List.mem_cons_of_mem _ hi)) run
    · cases run

end Kernel.Lineage
