module

public import Whitefoot.ConcurrencyProof.SerialShared
public import Whitefoot.ConcurrencyProof.SerialJoins
public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.MemberLineage.Divergence
public import Whitefoot.ConcurrencyProof.MemberLineage

/-!
# A site put back changes its own region alone

`lowerLocal`: what `LevelSite.lower` changes and reads is the region of the
site and its starter. `sitesApart`: two sites of one level that are open at
once have starters in different contexts, for in one context one starter
would be under a member of the other's site, one level too deep, or both
under different members of one site, where the later one is late and waits at
no join. Every root of a site's region is on the starter's side of each
context, or the state of an object its context holds, and one context holds an
object at a time. `relatedByRegion` reads `LevelRelated` site by site from the
two.

A machine that ended has the strands of the one its last step was taken from
(`Invariants.endKeeps`), so what is asked of strands is asked there.
-/

@[expose] public section


namespace Kernel

theorem Env.below_within (env : Env) (L : Nat) : (env.below L).Within env :=
  ⟨fun _ _ h => (Bool.and_eq_true_iff.mp h).1, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace SerialSites

open StrandLocal (SameOn)
open SerialJoins (Changed changed_cells same_cells same_dropped same_setRoot put_like dropped_other)

/-! ## Stores and strands -/

section store
variable {α : Type} {f : Store → α → Store} {l : List α} {x : Root} {Z : Root → Prop} {s t : Store}

/-- A write that leaves the store where the place names no part. -/
def putAt (s : Store) (p : Place) (w : Option Held) : Store := (s.put p w).getD s

theorem putAt_other (p : Place) (w : Option Held) (h : x ≠ p.root) : (putAt s p w).root? x = s.root? x := by
  unfold putAt
  cases put : s.put p w with
  | none => rfl
  | some t =>
    obtain ⟨v, rfl, _⟩ := FrameStep.put_root put
    exact Store.root?_setRoot_other _ _ h

theorem putAt_acts (p : Place) (w : Option Held) : (putAt s p w).acts = s.acts := by
  unfold putAt
  cases put : s.put p w with
  | none => rfl
  | some t =>
    obtain ⟨v, rfl, _⟩ := FrameStep.put_root put
    exact FrameStep.setRoot_acts _ _ _

theorem putAt_same (same : SameOn Z s t) {p : Place} (w : Option Held) (h : Z p.root) :
    SameOn Z (putAt s p w) (putAt t p w) := by
  unfold putAt
  cases put : s.put p w with
  | some s' =>
    obtain ⟨v, rfl, put'⟩ := put_like (same.root _ h) put
    rw [put']
    exact same_setRoot same _ _
  | none =>
    cases put' : t.put p w with
    | none => exact same
    | some t' =>
      obtain ⟨v, _, back⟩ := put_like (same.root _ h).symm put'
      rw [put] at back
      cases back

theorem fold_other (h : ∀ s, ∀ c ∈ l, (f s c).root? x = s.root? x) :
    ∀ s, (l.foldl f s).root? x = s.root? x := by
  induction l with
  | nil => exact fun _ => rfl
  | cons c l ih =>
    intro s
    rw [List.foldl_cons, ih fun s d hd => h s d (List.mem_cons_of_mem _ hd)]
    exact h s c List.mem_cons_self

theorem fold_acts (h : ∀ s c, (f s c).acts = s.acts) : ∀ (l : List α) s, (l.foldl f s).acts = s.acts
  | [], _ => rfl
  | c :: l, s => by rw [List.foldl_cons, fold_acts h l, h]

theorem fold_same (h : ∀ s t, ∀ c ∈ l, SameOn Z s t → SameOn Z (f s c) (f t c)) :
    ∀ s t, SameOn Z s t → SameOn Z (l.foldl f s) (l.foldl f t) := by
  induction l with
  | nil => exact fun _ _ same => same
  | cons c l ih =>
    intro s t same
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (fun s t d hd => h s t d (List.mem_cons_of_mem _ hd)) _ _ (h s t c List.mem_cons_self same)

theorem root_filter (g : Root → Bool) (roots : List (Root × Held)) (x : Root) :
    ((roots.filter fun e => g e.1).find? (·.1 == x)).map (·.2) =
      if g x = true then (roots.find? (·.1 == x)).map (·.2) else none := by
  by_cases h : g x = true
  · rw [ite_eq_left h, own_find?_filter_of_keeps (fun e : Root × Held => g e.1) (fun e => e.1 == x)
      (fun e he => by
        have eq : e.1 = x := beq_iff_eq.mp he
        show g e.1 = true
        rw [eq]
        exact h) roots]
  · rw [ite_eq_right h, own_find?_filter_of_drops (fun e : Root × Held => g e.1) (fun e => e.1 == x)
      (fun e he => by
        have eq : e.1 = x := beq_iff_eq.mp he
        show g e.1 = false
        rw [eq]
        exact Bool.eq_false_iff.mpr h) roots]
    rfl

end store

section machine
variable {P : Type} {m n : Machine P} {s : StrandId} {st x : Strand P}

theorem strand_other (m : Machine P) (st : Strand P) (h : s ≠ st.id) :
    (m.setStrand st).strand? s = m.strand? s := by
  show Strands.strandAt (Strands.setL m.strands st) s = Strands.strandAt m.strands s
  rw [Strands.strandAt_setL]
  cases look : Strands.strandAt m.strands s with
  | none => rfl
  | some x =>
    have ne : x.id ≠ st.id := by rw [(Strands.strandAt_some look).2]; exact h
    simp [ne]

theorem strand_self (look : m.strand? s = some x) (id : st.id = s) :
    (m.setStrand st).strand? s = some st :=
  ReplaySteps.found look id rfl

theorem changed_fields {W : Root → Prop} (h : Changed W m n) : n.strands = m.strands ∧ n.objects = m.objects ∧
    n.origins = m.origins ∧ n.members = m.members ∧ n.ended = m.ended := by
  have e := h.rest
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Machine.strands e).trans rfl
  · exact (congrArg Machine.objects e).trans rfl
  · exact (congrArg Machine.origins e).trans rfl
  · exact (congrArg Machine.members e).trans rfl
  · exact (congrArg Machine.ended e).trans rfl

end machine

/-! ## What putting a site back computes -/

section lower
variable {P : Type} {n n' r : Machine P} {o : LevelSite P} {st z : Strand P}

/-- A root of a copy of a member of the site. -/
def copyRoot (o : LevelSite P) : Root → Bool
  | .binding (y, 0) name => o.ids.contains y && name.startsWith copyPrefix
  | _ => false

/-- A root of a binding of one of the strand's activations. -/
def ownRoot (z : Strand P) : Root → Bool
  | .binding a _ => z.activations.contains a
  | _ => false

/-- The store with each part holding what `z`'s copy holds in `varied`. -/
def filled (o : LevelSite P) (z : Strand P) (s : Store) : Store :=
  o.parts.foldl (fun s x =>
    putAt s (o.site.starter.reached x.cell) (o.varied.store.get? (x.copy (z.id, 0)))) s

theorem inPlace_eq (o : LevelSite P) (z : Strand P) (s : Store) :
    o.inPlace z s = { filled o z s with
      roots := (filled o z s).roots.filter (fun e => (fun r => !copyRoot o r && !ownRoot z r) e.1) ++
        o.varied.store.roots.filter fun e => (fun r => ownRoot z r && !copyRoot o r) e.1 } := rfl

theorem inPlace_root (o : LevelSite P) (z : Strand P) (s : Store) (x : Root) :
    (o.inPlace z s).root? x =
      if copyRoot o x = true then none
      else if ownRoot z x = true then o.varied.store.root? x else (filled o z s).root? x := by
  rw [inPlace_eq]
  unfold Store.root?
  dsimp only
  rw [List.find?_append, Option.map_or, root_filter (fun r => !copyRoot o r && !ownRoot z r),
    root_filter (fun r => ownRoot z r && !copyRoot o r)]
  cases copyRoot o x <;> cases ownRoot z x <;> simp

theorem filled_acts (o : LevelSite P) (z : Strand P) (s : Store) : (filled o z s).acts = s.acts :=
  fold_acts (fun _ _ => putAt_acts _ _) _ _

theorem inPlace_acts (o : LevelSite P) (z : Strand P) (s : Store) : (o.inPlace z s).acts = s.acts := by
  rw [inPlace_eq]
  exact filled_acts o z s

/-- The starter's record once the site is put back: that of the member that
takes the steps, or after the site where every member completed. -/
def stacked (o : LevelSite P) (st : Strand P) : List (Strand P) → Strand P
  | [] => Strand.goto { st with mode := .run } o.site.next
  | z :: later =>
    { Strand.goto { st with mode := .run } o.site.next with
      frames := z.frames ++ later.flatMap (·.frames) ++ (Strand.goto { st with mode := .run } o.site.next).frames
      mode := z.mode
      pending := z.pending.map (Pending.onStack o.site z.id)
      windows := o.lowerWindows.getD st.windows
      holding := if z.holding.isEmpty then st.holding else z.holding
      readOnly := if z.holding.isEmpty then st.readOnly else z.readOnly }

/-- The store once the site is put back. -/
def placed (o : LevelSite P) (s : Store) : List (Strand P) → Store
  | [] => s
  | z :: _ => o.inPlace z s

theorem stacked_id (o : LevelSite P) (st : Strand P) (l : List (Strand P)) : (stacked o st l).id = st.id := by
  have e : (Strand.goto { st with mode := .run } o.site.next).id = st.id := StepWalk.goto_id _ _
  cases l <;> exact e

/-- The members that completed and their first activations. -/
def ended (o : LevelSite P) (n : Machine P) : List ActId := (o.split n).1.map fun x => (x.id, 0)

theorem reduced_some : o.reduced n = some r ↔ ∃ st q, n.strand? o.site.starter.id = some st ∧
    reduceCells n st.id st.reach (ended o n) 0 o.site.cells = .ok q ∧ r = q.dropActivations (ended o n) := by
  unfold LevelSite.reduced ended
  cases look : n.strand? o.site.starter.id with
  | none => simp
  | some st =>
    dsimp only
    cases red : reduceCells n st.id st.reach ((o.split n).1.map fun x => (x.id, 0)) 0 o.site.cells with
    | error e => simp [red]
    | ok q => simp [red, eq_comm]

theorem lower_some : o.lower n = some r ↔ ∃ st q, n.strand? o.site.starter.id = some st ∧
    o.reduced n = some q ∧
    r = ({ q with store := placed o q.store (o.split n).2 } : Machine P).setStrand (stacked o st (o.split n).2) := by
  unfold LevelSite.lower
  cases look : n.strand? o.site.starter.id with
  | none => simp
  | some st =>
    cases red : o.reduced n with
    | none => simp
    | some q =>
      dsimp only
      cases rest : (o.split n).2 with
      | nil =>
        constructor
        · intro h
          exact ⟨st, q, rfl, rfl, (Option.some.inj h).symm⟩
        · rintro ⟨st', q', h, h', rfl⟩
          cases h
          cases h'
          rfl
      | cons z later =>
        constructor
        · intro h
          exact ⟨st, q, rfl, rfl, (Option.some.inj h).symm⟩
        · rintro ⟨st', q', h, h', rfl⟩
          cases h
          cases h'
          rfl

theorem span_loop {α : Type} (p : α → Bool) : ∀ l acc : List α,
    List.span.loop p l acc = (acc.reverse ++ l.takeWhile p, l.dropWhile p)
  | [], acc => by simp [List.span.loop]
  | a :: l, acc => by
    cases h : p a with
    | true => simp [List.span.loop, h, span_loop p l (a :: acc)]
    | false => simp [List.span.loop, h]

theorem split_eq (o : LevelSite P) (n : Machine P) :
    o.split n = ((o.ids.filterMap n.strand?).takeWhile (·.completed),
      (o.ids.filterMap n.strand?).dropWhile (·.completed)) := by
  unfold LevelSite.split List.span
  rw [span_loop]
  rfl

theorem split_mem {x : Strand P} (h : x ∈ (o.split n).1 ∨ x ∈ (o.split n).2) :
    x.id ∈ o.ids ∧ n.strand? x.id = some x := by
  have mem : x ∈ o.ids.filterMap n.strand? := by
    rw [split_eq] at h
    rcases h with h | h
    · exact (List.takeWhile_sublist _).subset h
    · exact (List.dropWhile_sublist _).subset h
  obtain ⟨i, hi, look⟩ := List.mem_filterMap.mp mem
  have eq : x.id = i := ReplaySteps.foundId look
  rw [eq]
  exact ⟨hi, look⟩

theorem ended_mem {a : ActId} (h : a ∈ ended o n) : ∃ z ∈ o.ids, a = (z, 0) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨x.id, (split_mem (.inl hx)).1, rfl⟩

/-! ## The region -/

theorem region_targets {r : Root} (h : o.targets r) : o.region r := by
  cases r with
  | binding a name => exact .inr ⟨name, h⟩
  | state _ => exact h
  | constant _ => exact h
  | frozen _ => exact h
  | word _ => exact h

theorem region_member {y : StrandId} (h : y ∈ o.ids) {a : ActId} (sub : y <+: a.1) (name : String) :
    o.region (.binding a name) := .inl ⟨y, h, sub⟩

theorem region_copy {x : Root} (h : copyRoot o x = true) : o.region x := by
  unfold copyRoot at h
  split at h
  · rename_i y name
    exact region_member (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1) (List.prefix_refl _) _
  · cases h

/-- What `lowerLocal` reads of an open site: its starter's record, which
reaches the cells as at the launch, and the members' activations. -/
structure Known (o : LevelSite P) (n : Machine P) (st : Strand P) : Prop where
  look : n.strand? o.site.starter.id = some st
  redirect : st.reach.redirect = o.site.starter.reach.redirect
  own : ∀ z ∈ o.ids, ∀ x, n.strand? z = some x → ∀ a ∈ x.activations, z <+: a.1
  stored : ∀ x ∈ joinedParts n.store (ended o n) 0 o.site.cells, x ∈ o.parts

theorem Known.region_own (k : Known o n st) {z : Strand P} (hz : z ∈ (o.split n).2) {x : Root}
    (h : ownRoot z x = true) : o.region x := by
  unfold ownRoot at h
  split at h
  · rename_i a name
    obtain ⟨mem, look⟩ := split_mem (.inr hz)
    exact region_member mem (k.own _ mem _ look a (List.contains_iff_mem.mp h)) _
  · cases h

theorem filled_other {z : Strand P} {s : Store} {x : Root} (h : ¬ o.region x) :
    (filled o z s).root? x = s.root? x := by
  apply fold_other
  intro s x hx
  refine putAt_other _ _ fun e => h ?_
  rw [e]
  exact region_targets ⟨x, hx, rfl⟩

theorem filled_same {z : Strand P} {s t : Store} (same : SameOn o.region s t) :
    SameOn o.region (filled o z s) (filled o z t) := by
  apply fold_same _ _ _ same
  intro s t x hx same
  exact putAt_same same _ (region_targets ⟨x, hx, rfl⟩)

theorem placed_acts (o : LevelSite P) (s : Store) (l : List (Strand P)) : (placed o s l).acts = s.acts := by
  cases l with
  | nil => rfl
  | cons z _ => exact inPlace_acts o z s

theorem Known.placed_other (k : Known o n st) {s : Store} {x : Root} (h : ¬ o.region x) :
    (placed o s (o.split n).2).root? x = s.root? x := by
  cases rest : (o.split n).2 with
  | nil => rfl
  | cons z later =>
    show (o.inPlace z s).root? x = _
    rw [inPlace_root, ite_eq_right fun c => h (region_copy c),
      ite_eq_right fun c => h (k.region_own (by rw [rest]; exact List.mem_cons_self) c)]
    exact filled_other h

theorem placed_same {s t : Store} (l : List (Strand P)) (same : SameOn o.region s t) :
    SameOn o.region (placed o s l) (placed o t l) := by
  cases l with
  | nil => exact same
  | cons z later =>
    have fill := filled_same (z := z) same
    refine ⟨fun x hx => ?_, fun a name hx => ?_⟩
    · show (o.inPlace z t).root? x = (o.inPlace z s).root? x
      rw [inPlace_root, inPlace_root, fill.root x hx]
    · show a ∈ (o.inPlace z t).acts ↔ a ∈ (o.inPlace z s).acts
      rw [inPlace_acts, inPlace_acts]
      exact same.act a name hx

/-- The reductions change the site's cells and end its members' activations. -/
theorem Known.reduced_other (k : Known o n st) (red : o.reduced n = some r) :
    (∀ x, ¬ o.region x → r.store.root? x = n.store.root? x) ∧
    (∀ a, ¬ o.actRegion a → (a ∈ r.store.acts ↔ a ∈ n.store.acts)) ∧
    r.strands = n.strands ∧ r.objects = n.objects ∧ r.origins = n.origins ∧ r.members = n.members ∧
    r.ended = n.ended := by
  obtain ⟨st', q, look, cells, rfl⟩ := reduced_some.mp red
  cases Option.some.inj (k.look.symm.trans look)
  have change := changed_cells cells
  refine ⟨fun x hx => ?_, fun a ha => ?_, by have f := changed_fields change; exact f⟩
  · rw [dropped_other fun a ha name e => ?_, change.roots x ?_]
    · rintro ⟨cl, hc, e⟩
      rw [k.redirect] at e
      exact hx (by rw [e]; exact region_targets ⟨cl, k.stored cl hc, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ := ended_mem ha
      exact hx (by rw [e]; exact region_member hz (List.prefix_refl _) _)
  · rw [StrandOrigins.mem_dropAll, change.acts]
    refine ⟨fun h => h.1, fun h => ⟨h, fun mem => ?_⟩⟩
    obtain ⟨z, hz, rfl⟩ := ended_mem mem
    exact ha (.inl ⟨z, hz, List.prefix_refl _⟩)

theorem split_same (h : ∀ z ∈ o.ids, n'.strand? z = n.strand? z) : o.split n' = o.split n := by
  unfold LevelSite.split
  rw [WinFacts.filterMap_congr_mem o.ids h]

theorem same_region {s t : Store} (roots : ∀ x, o.region x → t.root? x = s.root? x)
    (acts : ∀ a, o.actRegion a → (a ∈ t.acts ↔ a ∈ s.acts)) : SameOn o.region s t :=
  ⟨roots, fun a _ h => acts a h⟩

/-- The parts that members that completed left something for are the same in
two machines that hold the same at the site. -/
theorem stored_same (same : o.SameAt n n') : joinedParts n'.store (ended o n') 0 o.site.cells =
    joinedParts n.store (ended o n) 0 o.site.cells := by
  have ends : ended o n' = ended o n := by unfold ended; rw [split_same same.members]
  rw [ends]
  refine joinedParts_congr (fun a ha i => ?_) _ _
  obtain ⟨z, hz, rfl⟩ := ended_mem ha
  exact FrameStep.get?_of_root (same.roots _ (region_member hz (List.prefix_refl _) _))

/-- The reductions read the region alone. -/
theorem Known.reduced_same (k : Known o n st) (same : o.SameAt n n') (red : o.reduced n = some r) :
    ∃ r', o.reduced n' = some r' ∧ SameOn o.region r.store r'.store ∧ r'.strands = n'.strands := by
  obtain ⟨st', q, look, cells, rfl⟩ := reduced_some.mp red
  cases Option.some.inj (k.look.symm.trans look)
  have split := split_same same.members
  have ends : ended o n' = ended o n := by unfold ended; rw [split]
  obtain ⟨q', cells', keep⟩ := same_cells (y' := st.id) (same_region same.roots same.acts)
    (fun cl hc => by rw [k.redirect]; exact region_targets ⟨cl, k.stored cl hc, rfl⟩)
    (fun a ha j => by
      obtain ⟨z, hz, rfl⟩ := ended_mem ha
      exact region_member hz (List.prefix_refl _) _) cells
  refine ⟨q'.dropActivations (ended o n), reduced_some.mpr
    ⟨st, q', same.starter.trans look, by rw [ends]; exact cells', by rw [ends]⟩, same_dropped keep _, ?_⟩
  exact (changed_fields (changed_cells cells')).1

theorem Known.lower_other (k : Known o n st) (low : o.lower n = some r) :
    (∀ x, ¬ o.region x → r.store.root? x = n.store.root? x) ∧
    (∀ a, ¬ o.actRegion a → (a ∈ r.store.acts ↔ a ∈ n.store.acts)) ∧
    (∀ s, s ≠ o.site.starter.id → r.strand? s = n.strand? s) ∧
    (r.objects = n.objects ∧ r.origins = n.origins ∧ r.members = n.members ∧ r.ended = n.ended) := by
  obtain ⟨st', q, look, red, rfl⟩ := lower_some.mp low
  cases Option.some.inj (k.look.symm.trans look)
  obtain ⟨roots, acts, strands, rest⟩ := k.reduced_other red
  refine ⟨fun x hx => (k.placed_other hx).trans (roots x hx), fun a ha => ?_, fun s hs => ?_, rest⟩
  · show a ∈ (placed o q.store (o.split n).2).acts ↔ _
    rw [placed_acts]
    exact acts a ha
  · rw [strand_other _ _ (by rw [stacked_id, ReplaySteps.foundId look]; exact hs)]
    exact StrandOrigins.strand?_same strands s

theorem Known.lower_starter (k : Known o n st) (low : o.lower n = some r) :
    r.strand? o.site.starter.id = some (stacked o st (o.split n).2) := by
  obtain ⟨st', q, look, red, rfl⟩ := lower_some.mp low
  cases Option.some.inj (k.look.symm.trans look)
  have here : q.strand? o.site.starter.id = some st :=
    (StrandOrigins.strand?_same (k.reduced_other red).2.2.1 _).trans look
  exact strand_self (m := { q with store := placed o q.store (o.split n).2 }) here
    ((stacked_id _ _ _).trans (ReplaySteps.foundId look))

theorem Known.lower_same (k : Known o n st) (same : o.SameAt n n') (low : o.lower n = some r) :
    ∃ r', o.lower n' = some r' ∧ o.SameLowered r r' := by
  obtain ⟨st', q, look, red, eq⟩ := lower_some.mp low
  cases Option.some.inj (k.look.symm.trans look)
  obtain ⟨q', red', keep, strands⟩ := k.reduced_same same red
  have split := split_same same.members
  have look' : n'.strand? o.site.starter.id = some st := same.starter.trans look
  have here : q'.strand? o.site.starter.id = some st := (StrandOrigins.strand?_same strands _).trans look'
  have last := placed_same (o.split n).2 keep
  refine ⟨_, lower_some.mpr ⟨st, q', look', red', rfl⟩, ?_⟩
  rw [split]
  refine ⟨fun x hx => ?_, fun a ha => ?_, ?_⟩
  · rw [eq]
    exact last.root x hx
  · rw [eq]
    exact last.act a "" ha
  · rw [k.lower_starter low]
    exact strand_self (m := { q' with store := placed o q'.store (o.split n).2 }) here
      ((stacked_id _ _ _).trans (ReplaySteps.foundId look))

end lower

/-! ## The machine an execution's strands are read at -/

section execution
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain}
  {a m n u : Machine P} {b : MemberSite P} {o p : LevelSite P} {s t : StrandId} {st x y : Strand P}

/-- The facts of a member at every machine the execution's code can reach
under `env`. -/
def Everywhere (c : C) (env : Env) (J : Judges Q) (T : CellDomain) : Prop :=
  ∀ u : Machine P, Reaches c env (Machine.start c) u →
    ∃ (V : Views Q) (den : Denotes Q), MemberFacts c env J V den T u

theorem everywhere (h : ChoiceFaithful (P := P) c env J T) (L : Nat) :
    Everywhere (P := P) c (env.below L) J T :=
  fun u path => (h _ u (env.below_within L) path).1

theorem Everywhere.preserves (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) : Lineage.Preserves c env u := by
  obtain ⟨_, _, facts⟩ := all u reach
  exact SerialJoins.preserves facts live

theorem Everywhere.state (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) : Lineage.State c env u u :=
  (all.preserves reach live).state ⟨reach, .refl _⟩

theorem Everywhere.ordinary (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) : Ordinary.State u u := by
  obtain ⟨_, _, facts⟩ := all u reach
  exact Ordinary.stateAlong (Ordinary.advances facts live) ⟨reach, .refl _⟩

/-- `u` has the strands and the taken members of `n`. -/
structure Stands (u n : Machine P) : Prop where
  strands : u.strands = n.strands
  members : ∀ y k, k.taken = true → ((y, k) ∈ u.members ↔ (y, k) ∈ n.members)

theorem Stands.refl (n : Machine P) : Stands n n := ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem Stands.look (h : Stands u n) (s : StrandId) : u.strand? s = n.strand? s :=
  StrandOrigins.strand?_same h.strands s

theorem Stands.context (h : Stands u n) (s : StrandId) : IsContext u s ↔ IsContext n s := by
  unfold IsContext
  rw [h.look]

theorem Stands.level (h : Stands u n) (L : Nat) (z : StrandId) : u.levelMember L z = n.levelMember L z := by
  rw [Bool.eq_iff_iff]
  unfold Machine.levelMember
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨y, k⟩, mem, test⟩
    have test' := test
    simp only [Bool.and_eq_true] at test'
    exact ⟨(y, k), (h.members y k test'.1.2).mp mem, test⟩
  · rintro ⟨⟨y, k⟩, mem, test⟩
    have test' := test
    simp only [Bool.and_eq_true] at test'
    exact ⟨(y, k), (h.members y k test'.1.2).mpr mem, test⟩

/-- The step that ends an execution is taken from a machine with the same
strands and taken members. -/
theorem last_stands {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (last : stepAt c env u src = some n) (ended : n.ended ≠ none) : u.ended = none ∧ Stands u n := by
  have running : u.ended = none := by
    cases was : u.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c env u src (by rw [was]; rfl)] at last
      cases last
  have strands := (Invariants.endKeeps last running ended).1.symm
  refine ⟨running, strands, fun y k taken => ⟨fun mem => ?_, fun mem => ?_⟩⟩
  · exact (FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) last).members _ mem
  · refine Classical.byContradiction fun new => ?_
    have none := Birth.bornAbsent reach last mem new taken
    obtain ⟨st, look⟩ := Birth.listed (reach.tail last) y k mem taken
    rw [StrandOrigins.strand?_same strands, look] at none
    cases none

/-- An execution from a machine that has not ended goes through one that has
not either and has the last one's strands. -/
theorem before_end (reach : Reaches c env (Machine.start c) a) (path : Reaches c env a n)
    (live : a.ended = none) : ∃ u, Reaches c env a u ∧ u.ended = none ∧ Stands u n := by
  cases ended : n.ended with
  | none => exact ⟨n, path, ended, .refl n⟩
  | some v =>
    rcases path.last with rfl | ⟨u, src, before, last⟩
    · rw [live] at ended
      cases ended
    · obtain ⟨running, stands⟩ := last_stands (Lineage.append reach before) last
        (by rw [ended]; exact Option.some_ne_none v)
      exact ⟨u, before, running, stands⟩

theorem serial_last (path : SerialReaches c env a n) :
    n = a ∨ ∃ u src, SerialReaches c env a u ∧ stepAt c env u src = some n := by
  induction path with
  | refl => exact .inl rfl
  | step a b d src late first _ ih =>
    rcases ih with rfl | ⟨u, src', reach, last⟩
    · exact .inr ⟨a, src, .refl _, first⟩
    · exact .inr ⟨u, src', .step _ _ _ _ late first reach, last⟩

theorem serial_before_end (path : SerialReaches c env (Machine.start c) n) :
    ∃ u, SerialReaches c env (Machine.start c) u ∧ u.ended = none ∧ Stands u n := by
  cases ended : n.ended with
  | none => exact ⟨n, path, ended, .refl n⟩
  | some v =>
    rcases serial_last path with rfl | ⟨u, src, before, last⟩
    · cases ended
    · obtain ⟨running, stands⟩ := last_stands before.reaches last
        (by rw [ended]; exact Option.some_ne_none v)
      exact ⟨u, before, running, stands⟩

/-- A launch ends no execution. -/
theorem launch_open (occ : b.Occurs c env n) : b.before.ended = none ∧ b.start.ended = none := by
  obtain ⟨_, look, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, _⟩ := occ
  have live : b.before.ended = none := by
    cases was : b.before.ended with
    | none => rfl
    | some w =>
      have none := endedTakesNoStep C P c env b.before (.strand b.starter.id) (by rw [was]; rfl)
      change stepBy c env b.before b.starter.id = _ at none
      rw [none] at step
      cases step
  refine ⟨live, ?_⟩
  cases now : b.start.ended with
  | none => rfl
  | some w =>
    exfalso
    rcases endsOnlyByItsSource C P c env b.before b.start (.strand b.starter.id) step live
      (by rw [now]; exact Option.some_ne_none w) with eq | ⟨s, fs', ctl, eq, ends, how⟩
    · cases eq
    · cases eq
      obtain ⟨st, f, store, evs', look', _, _, frames', row'⟩ := ends
      cases Option.some.inj (look.symm.trans look')
      obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans frames')
      rw [row] at row'
      cases row'
      rcases how with ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ <;> cases eq

/-- The interval from a launch to a machine of the execution with the
strands of its last one. -/
theorem since_launch (all : Everywhere (P := P) c env J T) (occ : b.Occurs c env n) :
    ∃ u, Reaches c env b.start u ∧ u.ended = none ∧ Stands u n ∧ b.Occurs c env u ∧
      Lineage.Preserves c env u ∧ Lineage.State c env u b.before ∧ Lineage.State c env u u ∧
      Lineage.Span b.before u := by
  obtain ⟨live, begun⟩ := launch_open occ
  obtain ⟨reach, here, mode, idle, frames, row, chosen, step, rest⟩ := occ
  have onward : Reaches c env b.before b.start := .step _ _ _ (.strand b.starter.id) step (.refl _)
  obtain ⟨u, path, running, stands⟩ := before_end (Lineage.append reach onward) rest begun
  have whole := Lineage.append onward path
  have steps := all.preserves (Lineage.append reach whole) running
  have start := steps.state ⟨reach, whole⟩
  obtain ⟨finish, span⟩ := steps.interval reach start whole (.refl _)
  exact ⟨u, path, running, stands, ⟨reach, here, mode, idle, frames, row, chosen, step, path⟩, steps, start,
    finish, span⟩

/-- What a strand reaches through copies is what it reached at a launch it
made. -/
theorem redirect_kept (all : Everywhere (P := P) c env J T) (occ : b.Occurs c env n)
    (look : n.strand? b.starter.id = some st) : st.redirect = b.starter.redirect := by
  obtain ⟨u, _, _, stands, occ', _, start, finish, span⟩ := since_launch all occ
  have here := occ'.2.1
  have now : u.strand? b.starter.id = some st := (stands.look _).trans look
  obtain ⟨v, hv, keep⟩ := span.strand _ _ here
  cases Option.some.inj (now.symm.trans hv)
  cases member : b.starter.member with
  | true =>
    have eq := congrArg StrandReach.redirect (keep.inheritReach member)
    rwa [Lineage.reachRedirect, Lineage.reachRedirect] at eq
  | false =>
    rw [((finish.get now).within (keep.member.trans member)).2, ((start.get here).within member).2]

/-- A member of a launch is a member's strand. -/
theorem site_member (all : Everywhere (P := P) c env J T) (occ : b.Occurs c env n) {k : MemberKey}
    (starts : b.Starts s k) (look : n.strand? s = some x) : x.member = true := by
  obtain ⟨u, path, _, stands, occ', steps, _, finish, _⟩ := since_launch all occ
  exact finish.member ((stands.look _).trans look)
    ⟨steps.recorded occ' path (.refl _) starts, starts.2.2.1⟩

theorem activations_under (sound : Lineage.Sound u x) : ∀ a ∈ x.activations, x.id <+: a.1 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    have frame := sound.stack.frame f hf
    rw [frame.origin]
    exact frame.owner.under
  · obtain ⟨q, hq, eq⟩ := List.mem_filterMap.mp h
    cases q with
    | drop act =>
      cases Option.some.inj eq
      have owed : a.1 = x.origin ∧ _ := sound.pending _ hq
      rw [owed.1]
      exact sound.owner.under
    | release _ _ => cases eq
    | endOfLife _ _ => cases eq

theorem known (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) n)
    (site : o.Open c env T n) : ∃ st, Known o n st := by
  obtain ⟨st, look, _⟩ := site.waiting
  refine ⟨st, look, by rw [site.reach st look], ?_, site.stored⟩
  · intro z _ x hx a ha
    obtain ⟨u, path, running, stands⟩ := before_end (.refl _) reach rfl
    have now : u.strand? z = some x := (stands.look _).trans hx
    have sub := activations_under ((all.state path running).get now) a ha
    rwa [ReplaySteps.foundId hx] at sub

/-! ## Two sites of one level -/

/-- The starter of an open site of level `L`, as it waits. -/
structure Waiter (L : Nat) (o : LevelSite P) (u : Machine P) (st : Strand P) : Prop where
  id : st.id = o.site.starter.id
  look : u.strand? st.id = some st
  live : st.completed = false
  idle : st.pending = []
  mode : st.mode = .joining o.ids o.site.cells o.site.next
  level : st.origin.length = L
  redirect : st.reach.redirect = o.site.starter.reach.redirect
  members : ∀ w ∈ o.ids, ∃ i, w = st.origin ++ [i]
  present : ∀ w ∈ o.ids, ∃ x, u.strand? w = some x ∧ x.member = true
  inside : ∀ x ∈ o.parts, x.In o.site.cells
  cell_root : ∀ x ∈ o.parts, (∃ act name, (o.site.starter.reached x.cell).root = .binding act name) ∨
    ∃ i, (o.site.starter.reached x.cell).root = .state i ∧ i ∈ st.reach.holding

theorem write_root {a : Access} {s : Store} {hs : List ObjId} (write : a.kind = .write) (claim : a.claim = false)
    (ok : a.defined s hs = true) :
    (∃ act name, a.place.root = .binding act name) ∨ ∃ i, a.place.root = .state i ∧ i ∈ hs := by
  have admitted := (Bool.and_eq_true_iff.mp ok).2
  unfold Access.admitted at admitted
  cases root : a.place.root with
  | binding act name => exact .inl ⟨act, name, rfl⟩
  | state i =>
    rw [root] at admitted
    exact .inr ⟨i, rfl, List.contains_iff_mem.mp admitted⟩
  | constant _ => rw [root] at admitted; simp [write] at admitted
  | frozen _ => rw [root] at admitted; simp [write] at admitted
  | word _ => rw [root] at admitted; simp [write, claim] at admitted

/-- A part a site is compared at is in a binding, or in the state of an object
the starter reaches. -/
theorem target_root (all : Everywhere (P := P) c env J T) (occ : b.Occurs c env n) {x : CellPart}
    (used : b.Uses c env x) : (∃ act name, (b.starter.reached x.cell).root = .binding act name) ∨
      ∃ i, (b.starter.reached x.cell).root = .state i ∧ i ∈ b.starter.reach.holding := by
  obtain ⟨u, path, _, _, occ', _⟩ := since_launch all occ
  obtain ⟨_, _, facts⟩ := all u (Lineage.append (Lineage.append occ.1
    (.step _ _ _ (.strand b.starter.id) occ.2.2.2.2.2.2.2.1 (.refl _))) path)
  have target := ((facts.sites b occ').1.2 x used).2
    { kind := .write, place := x.cell.redirectBy b.starter.reach.redirect }
    (by unfold CellPart.reductionAccesses; dsimp only; cases x.family <;> simp)
  rcases write_root rfl rfl target.2.1 with found | ⟨i, root, held⟩
  · exact .inl found
  · refine .inr ⟨i, root, ?_⟩
    have held : i ∈ b.starter.reach.writeHolding := held
    unfold StrandReach.writeHolding at held
    split at held
    · cases held
    · exact List.mem_of_mem_take held

theorem waiter (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) (stands : Stands u n) {L : Nat} (level : o.site.frame.origin.length = L)
    (site : o.Open c env T n) : ∃ st, Waiter L o u st := by
  obtain ⟨st, look, idle, mode, frames⟩ := site.waiting
  have id := ReplaySteps.foundId look
  obtain ⟨fs, top⟩ := site.launch.2.2.2.2.1
  have shape : st.frames = o.site.frame :: fs := frames.trans top
  have origin : st.origin = o.site.frame.origin := by simp only [Strand.origin, shape]
  have now : u.strand? st.id = some st := by rw [id]; exact (stands.look _).trans look
  refine ⟨st, id, now, ?_, idle, mode, by rw [origin]; exact level, by rw [site.reach st look], ?_, ?_,
    fun x hx => (site.used x hx).1, fun x hx => ?_⟩
  · cases done : st.completed with
    | false => rfl
    | true =>
      have none := ((all.state reach live).get now).finished done
      rw [shape] at none
      cases none
  · intro w hw
    obtain ⟨k, starts⟩ := (site.children w).mp hw
    exact ⟨_, by rw [origin, ← starts.1]; exact starts.2.2.2.2.1⟩
  · intro w hw
    obtain ⟨x, hx⟩ := site.ordered.2 w hw
    obtain ⟨k, starts⟩ := (site.children w).mp hw
    exact ⟨x, (stands.look _).trans hx, site_member all site.launch starts hx⟩
  · rw [site.reach st look]
    exact target_root all site.launch (site.used x hx)

/-- Strands neither of which is under the other and which the same contexts
enclose run for different members of one site. -/
theorem fork (steps : Lineage.Preserves c env u) (h : Lineage.State c env u u)
    (gx : u.strand? x.id = some x) (lx : x.completed = false)
    (gy : u.strand? y.id = some y) (ly : y.completed = false) (same : Lineage.SameContext u x.id y.id)
    (left : ¬ x.id <+: y.id) (right : ¬ y.id <+: x.id) : Lineage.Fork c env u u x.id y.id := by
  revert same left right
  refine h.climb (fun t => Lineage.SameContext u t.id y.id → ¬ t.id <+: y.id → ¬ y.id <+: t.id →
    Lineage.Fork c env u u t.id y.id) ?_ ?_ x gx lx
  · intro t ht _ ctx same left _
    exact absurd ((same t.id ⟨t, ht, ctx⟩).mp (Lineage.self _)) left
  · intro t ht live member b p js occ reached wait ih same left right
    have ok := h.get wait.lookup
    have sub := (wait.above ok).1
    have above : Lineage.SameContext u p.id y.id := by
      intro z hz
      rw [← same z hz]
      refine ⟨fun pre => Lineage.chain pre sub, fun pre => ?_⟩
      obtain ⟨d, found, ctx⟩ := hz
      rcases (wait.edge ok).parent ok.owner ⟨_, found⟩ pre with pre | eq
      · exact pre
      · rw [eq, ht] at found
        cases found
        rw [member] at ctx
        cases ctx
    by_cases pre : p.id <+: y.id
    · have diff : p.id ≠ y.id := fun eq => right (by rw [← eq]; exact sub)
      obtain ⟨w, hw, branch⟩ := h.below wait.atParent wait.mode gy ly pre diff
        (fun z hz sub => (above z hz).mpr sub)
      obtain ⟨k, first⟩ := wait.siblings t.id wait.listed
      obtain ⟨l, second⟩ := wait.siblings w hw
      have ne : t.id ≠ w := fun eq => left (by rw [eq]; exact branch)
      exact ⟨b, t.id, w, k, l, occ, reached, first, second, Lineage.siblings first second ne,
        steps.recorded occ reached (.refl _) first, steps.recorded occ reached (.refl _) second,
        Lineage.self _, branch⟩
    · exact (ih above pre fun back => right (Lineage.chain back sub)).extend sub

/-- Of two such strands the one for the later member is late. -/
theorem fork_late (h : Lineage.State c env u u) (gx : u.strand? x.id = some x) (lx : x.completed = false)
    (gy : u.strand? y.id = some y) (ly : y.completed = false) (f : Lineage.Fork c env u u x.id y.id) :
    AfterIncomplete u x.origin ∨ AfterIncomplete u y.origin := by
  obtain ⟨b, z, w, k, l, _, _, first, second, ne, mem, mem', subz, subw⟩ := f
  have origin : k.origin = l.origin := first.1.trans second.1.symm
  have site : k.site = l.site := by rw [first.2.1, second.2.1, origin]
  obtain ⟨zt, _, _, _, hz, unz, _⟩ := h.ancestor gx lx ⟨mem, first.2.2.1⟩ subz
  obtain ⟨wt, _, _, _, hw, unw, _⟩ := h.ancestor gy ly ⟨mem', second.2.2.1⟩ subw
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact .inr ⟨l, ⟨w, Lineage.chain subw (h.get gy).owner.under, mem'⟩, second.2.2.1, z, k, zt, mem,
      first.2.2.1, origin, site, lt, hz, unz⟩
  · exact .inl ⟨k, ⟨z, Lineage.chain subz (h.get gx).owner.under, mem⟩, first.2.2.1, w, l, wt, mem',
      second.2.2.1, origin.symm, site.symm, lt, hw, unw⟩

theorem Waiter.above {L : Nat} (h : Lineage.State c env u u) (w : Waiter L o u x) (v : Waiter L p u y)
    (same : Lineage.SameContext u x.id y.id) (ne : x.id ≠ y.id) : ¬ x.id <+: y.id := by
  intro pre
  obtain ⟨z, hz, sub⟩ := h.below w.look w.mode v.look v.live pre ne fun z hz s => (same z hz).mpr s
  obtain ⟨i, rfl⟩ := w.members z hz
  have long := Lineage.lengthLe (Lineage.chain sub (h.get v.look).owner.under)
  rw [v.level] at long
  simp only [List.length_append, List.length_cons, List.length_nil, w.level] at long
  omega

/-- In a serial execution two starters that wait at sites of one level are in
different contexts. -/
theorem contexts_apart (all : Everywhere (P := P) c env J T) (path : SerialReaches c env (Machine.start c) u)
    (live : u.ended = none) {L : Nat} (w : Waiter L o u x) (v : Waiter L p u y) (ne : x.id ≠ y.id) :
    ∃ z, z ≠ [] ∧ IsContext u z ∧ ¬ (z <+: x.id ↔ z <+: y.id) := by
  refine Classical.byContradiction fun no => ?_
  have same : Lineage.SameContext u x.id y.id := by
    intro z hz
    by_cases root : z = []
    · subst z
      exact ⟨fun _ => ⟨y.id, rfl⟩, fun _ => ⟨x.id, rfl⟩⟩
    · exact Classical.byContradiction fun bad => no ⟨z, root, hz, bad⟩
  have h := all.state path.reaches live
  obtain ⟨_, _, facts⟩ := all u path.reaches
  have split := fork (all.preserves path.reaches live) h w.look w.live v.look v.live same
    (w.above h v same ne) (v.above h w (fun z hz => (same z hz).symm) (Ne.symm ne))
  have early := SerialJoins.joining_not_late facts live path
  rcases fork_late h w.look w.live v.look v.live split with late | late
  · refine early x.id x _ _ _ w.look w.live w.mode ?_
    rw [show u.originOf x.id = x.origin by simp [Machine.originOf, w.look]]
    exact late
  · refine early y.id y _ _ _ v.look v.live v.mode ?_
    rw [show u.originOf y.id = y.origin by simp [Machine.originOf, v.look]]
    exact late

/-- An object a strand that has not completed reaches is held by a strand
above it that each context above it is above. -/
theorem holder (h : Lineage.State c env u u) (gx : u.strand? x.id = some x) (lx : x.completed = false) :
    ∀ i ∈ x.reach.holding, ∃ t ∈ u.strands, i ∈ t.holding ∧ t.id <+: x.id ∧
      ∀ z, IsContext u z → z <+: x.id → z <+: t.id := by
  refine h.climb (fun v => ∀ i ∈ v.reach.holding, ∃ t ∈ u.strands, i ∈ t.holding ∧ t.id <+: v.id ∧
    ∀ z, IsContext u z → z <+: v.id → z <+: t.id) ?_ ?_ x gx lx
  · intro t ht _ ctx i hi
    refine ⟨t, List.mem_of_find?_eq_some ht, ?_, Lineage.self _, fun _ _ sub => sub⟩
    unfold Strand.reach at hi
    split at hi
    · simp [((h.get ht).within ctx).1] at hi
    · exact hi
  · intro t ht _ member b p js _ _ wait ih i hi
    rw [wait.holding] at hi
    obtain ⟨w, hw, held, pre, above⟩ := ih i hi
    have ok := h.get wait.lookup
    refine ⟨w, hw, held, Lineage.chain pre (wait.above ok).1, fun z hz sub => above z hz ?_⟩
    obtain ⟨d, found, ctx⟩ := hz
    rcases (wait.edge ok).parent ok.owner ⟨_, found⟩ sub with pre | eq
    · exact pre
    · rw [eq, ht] at found
      cases found
      rw [member] at ctx
      cases ctx

/-- Every activation of a site's region is on its starter's side of each
context. -/
theorem Waiter.side (h : Lineage.State c env u u) (ord : Ordinary.State u u) {L : Nat} (w : Waiter L o u st)
    {z : StrandId} (ctx : IsContext u z) {a : ActId} (act : o.actRegion a) :
    z <+: st.id ↔ z <+: a.1 := by
  have owner := (h.get w.look).owner
  rcases act with ⟨y, hy, sub⟩ | ⟨name, cl, hc, root⟩
  · obtain ⟨i, edge⟩ := w.members y hy
    obtain ⟨x, hx, member⟩ := w.present y hy
    constructor
    · intro pre
      refine Lineage.chain (Lineage.chain (Lineage.chain pre owner.under) ⟨[i], edge.symm⟩) sub
    · intro pre
      obtain ⟨t, ht, free⟩ := _root_.id ctx
      have low : z <+: y := by
        rcases Nat.le_total z.length y.length with le | le
        · exact Lineage.shorter pre sub le
        · obtain ⟨x', hx', free'⟩ := h.contexts t (Lineage.lookupSelf ht) free y ⟨x, hx⟩
            (by rw [Lineage.foundId ht]; exact Lineage.shorter sub pre le)
          cases Option.some.inj (hx.symm.trans hx')
          rw [member] at free'
          cases free'
      rw [edge] at low
      rcases Lineage.lastChild low with low | eq
      · exact owner.longest z ⟨t, ht⟩ low
      · rw [eq, ← edge, hx] at ht
        cases ht
        rw [member] at free
        cases free
  · have ok := ord.strands st (List.mem_of_find?_eq_some w.look)
    obtain ⟨c, mem, _, part⟩ := (w.inside cl hc).mem
    have cell := ok.copies.redirect (Ordinary.Local.part (c := c.places)
      ((ok.joining _ _ _ w.mode).2.1 c mem) part)
    exact cell a name (by
      show (cl.cell.redirectBy st.reach.redirect).root = _
      rw [w.redirect]
      exact root) z ctx

/-- The regions of two sites whose starters a context tells apart share no
root and no activation. -/
theorem regions_apart (all : Everywhere (P := P) c env J T) (reach : Reaches c env (Machine.start c) u)
    (live : u.ended = none) {L : Nat} (w : Waiter L o u x) (v : Waiter L p u y) {z : StrandId}
    (ctx : IsContext u z) (apart : ¬ (z <+: x.id ↔ z <+: y.id)) :
    (∀ r, o.region r → ¬ p.region r) ∧ ∀ a, o.actRegion a → ¬ p.actRegion a := by
  have h := all.state reach live
  have ord := all.ordinary reach live
  have acts : ∀ a, o.actRegion a → ¬ p.actRegion a := fun a left right =>
    apart ((w.side h ord ctx left).trans (v.side h ord ctx right).symm)
  refine ⟨fun r left right => ?_, acts⟩
  have cells : o.targets r → p.targets r → (∀ a name, r ≠ .binding a name) → False := by
    rintro ⟨cl, hc, root⟩ ⟨cl', hc', root'⟩ free
    rcases w.cell_root cl hc with ⟨a, name, eq⟩ | ⟨i, eq, held⟩
    · exact free a name (root.symm.trans eq)
    rcases v.cell_root cl' hc' with ⟨a, name, eq'⟩ | ⟨j, eq', held'⟩
    · exact free a name (root'.symm.trans eq')
    have ij : i = j := by
      have e := (eq.symm.trans root).trans (root'.symm.trans eq')
      exact Root.state.inj e
    subst ij
    obtain ⟨t, ht, has, sub, above⟩ := holder h w.look w.live i held
    obtain ⟨t', ht', has', sub', above'⟩ := holder h v.look v.live i held'
    have one := ord.exclusive t ht t' ht' i has has'
    exact apart ⟨fun pre => Lineage.chain (by rw [← one]; exact above z ctx pre) sub',
      fun pre => Lineage.chain (by rw [one]; exact above' z ctx pre) sub⟩
  cases r with
  | binding a name => exact acts a left right
  | state _ => exact cells left right fun _ _ e => by cases e
  | constant _ => exact cells left right fun _ _ e => by cases e
  | frozen _ => exact cells left right fun _ _ e => by cases e
  | word _ => exact cells left right fun _ _ e => by cases e

/-- A starter of a site of level `L` is no member of one. -/
theorem Waiter.no_member (h : Lineage.State c env u u) {L : Nat} (w : Waiter L o u st) :
    u.levelMember L st.id = false := by
  cases member : u.levelMember L st.id with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨⟨z, k⟩, mem, test⟩ := List.any_eq_true.mp member
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨⟨rfl, taken⟩, level⟩ := test
    obtain ⟨b, _, starts, _⟩ := h.launch st w.look w.live k ⟨mem, taken⟩
    have long := Lineage.lengthLe (h.get w.look).owner.under
    rw [w.level, starts.2.2.2.2.1] at long
    simp only [List.length_append, List.length_cons, List.length_nil, level] at long
    omega

end execution

/-! ## Merging the parts -/

section merge
variable {α : Type} {base v y : α} {parts : List α}

/-- Where one part may differ from the base, the merge is that part. -/
theorem merged_at (mem : y ∈ parts) (rest : ∀ w ∈ parts, w = y ∨ w = base) : Merged base parts v ↔ v = y := by
  constructor
  · intro h
    by_cases eq : y = base
    · rw [eq]
      exact h.1 fun w hw => (rest w hw).elim (fun e => e.trans eq) id
    · exact h.2 y mem eq
  · rintro rfl
    exact ⟨fun all => all _ mem, fun w hw ne => ((rest w hw).resolve_right ne).symm⟩

theorem merged_base (rest : ∀ w ∈ parts, w = base) : Merged base parts v ↔ v = base :=
  ⟨fun h => h.1 rest, fun e => ⟨fun _ => e, fun w hw ne => absurd (rest w hw) ne⟩⟩

theorem nodup_inj {β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, h, _, _, _ => by cases h
  | c :: l, nodup, a, ha, b, hb, eq => by
    obtain ⟨new, rest⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp ha with here | here <;> rcases List.mem_cons.mp hb with there | there
    · rw [here, there]
    · exact absurd (List.mem_map.mpr ⟨b, there, by rw [← eq, here]⟩) new
    · exact absurd (List.mem_map.mpr ⟨a, here, by rw [eq, there]⟩) new
    · exact nodup_inj rest a here b there eq

end merge

end SerialSites

open SerialSites in
theorem lowerLocal : LowerLocal := by
  intro C P Q _ c env J T L n o above site r low
  obtain ⟨st, k⟩ := known (everywhere above.faithful _) above.outside.reaches site.isOpen
  obtain ⟨roots, acts, strands, rest⟩ := k.lower_other low
  exact ⟨roots, acts, strands, rest, fun n' same => k.lower_same same low⟩

open SerialSites in
theorem sitesApart : SitesApart := by
  intro C P Q _ c env J T L n o p above site site' ne
  have all := everywhere above.faithful (L + 1)
  obtain ⟨u, path, live, stands⟩ := serial_before_end above.outside
  obtain ⟨x, w⟩ := waiter all path.reaches live stands site.level site.isOpen
  obtain ⟨y, v⟩ := waiter all path.reaches live stands site'.level site'.isOpen
  obtain ⟨z, root, ctx, apart⟩ := contexts_apart all path live w v (by rw [w.id, v.id]; exact ne)
  refine ⟨⟨z, root, (stands.context z).mp ctx, ?_⟩, regions_apart all path.reaches live w v ctx apart⟩
  rw [← w.id, ← v.id]
  exact apart

open SerialSites in
theorem relatedByRegion : RelatedByRegion := by
  intro C P Q _ c env J T L m n os above sites
  have all := everywhere above.faithful (L + 1)
  obtain ⟨u, path, live, stands⟩ := serial_before_end above.outside
  have apart : ∀ o ∈ os, ∀ p ∈ os, o = p ∨ o.site.starter.id ≠ p.site.starter.id ∧
      (∀ x, o.region x → ¬ p.region x) ∧ ∀ a, o.actRegion a → ¬ p.actRegion a := by
    intro o ho p hp
    by_cases same : o.site.starter.id = p.site.starter.id
    · exact .inl (nodup_inj sites.distinct o ho p hp same)
    · exact .inr ⟨same, (sitesApart C P Q c env J T L n o p above (sites.sites o ho) (sites.sites p hp) same).2⟩
  have starter : ∀ o ∈ os, n.levelMember L o.site.starter.id = false := by
    intro o ho
    obtain ⟨x, w⟩ := waiter all path.reaches live stands (sites.sites o ho).level (sites.sites o ho).isOpen
    rw [← stands.level, ← w.id]
    exact w.no_member (all.state path.reaches live)
  have part : ∀ {w : Machine P}, w ∈ n.lowered os → ∃ p ∈ os, p.lower n = some w := fun h =>
    List.mem_filterMap.mp h
  have local' := fun p hp w low => lowerLocal C P Q c env J T L n p above (sites.sites p hp) w low
  -- At a site's region and starter one part differs, elsewhere none does.
  have rootAt : ∀ o ∈ os, ∀ r, o.lower n = some r → ∀ x, o.region x →
      (Merged (n.store.root? x) ((n.lowered os).map (·.store.root? x)) (m.store.root? x) ↔
        m.store.root? x = r.store.root? x) := by
    intro o ho r low x hx
    refine merged_at (List.mem_map.mpr ⟨r, List.mem_filterMap.mpr ⟨o, ho, low⟩, rfl⟩) ?_
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨p, hp, low'⟩ := part hw
    rcases apart o ho p hp with rfl | ⟨_, regions, _⟩
    · exact .inl (by rw [Option.some.inj (low.symm.trans low')])
    · exact .inr ((local' p hp w low').1 x (regions x hx))
  have rootOff : ∀ x, (∀ o ∈ os, ¬ o.region x) →
      (Merged (n.store.root? x) ((n.lowered os).map (·.store.root? x)) (m.store.root? x) ↔
        m.store.root? x = n.store.root? x) := by
    intro x hx
    refine merged_base fun v hv => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨p, hp, low'⟩ := part hw
    exact (local' p hp w low').1 x (hx p hp)
  have actAt : ∀ o ∈ os, ∀ r, o.lower n = some r → ∀ a, o.actRegion a →
      (Merged (decide (a ∈ n.store.acts)) ((n.lowered os).map fun r => decide (a ∈ r.store.acts))
        (decide (a ∈ m.store.acts)) ↔ (a ∈ m.store.acts ↔ a ∈ r.store.acts)) := by
    intro o ho r low a ha
    refine (merged_at (List.mem_map.mpr ⟨r, List.mem_filterMap.mpr ⟨o, ho, low⟩, rfl⟩) ?_).trans
      decide_eq_decide
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨p, hp, low'⟩ := part hw
    rcases apart o ho p hp with rfl | ⟨_, _, acts⟩
    · exact .inl (by rw [Option.some.inj (low.symm.trans low')])
    · exact .inr (decide_eq_decide.mpr ((local' p hp w low').2.1 a (acts a ha)))
  have actOff : ∀ a, (∀ o ∈ os, ¬ o.actRegion a) →
      (Merged (decide (a ∈ n.store.acts)) ((n.lowered os).map fun r => decide (a ∈ r.store.acts))
        (decide (a ∈ m.store.acts)) ↔ (a ∈ m.store.acts ↔ a ∈ n.store.acts)) := by
    intro a ha
    refine (merged_base fun v hv => ?_).trans decide_eq_decide
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨p, hp, low'⟩ := part hw
    exact decide_eq_decide.mpr ((local' p hp w low').2.1 a (ha p hp))
  have strandAt : ∀ o ∈ os, ∀ r, o.lower n = some r → ∀ v : Option (Strand P),
      (Merged ((n.strand? o.site.starter.id).map Strand.bare)
        ((n.lowered os).map fun r => (r.strand? o.site.starter.id).map Strand.bare) v ↔
        v = (r.strand? o.site.starter.id).map Strand.bare) := by
    intro o ho r low v
    refine merged_at (List.mem_map.mpr ⟨r, List.mem_filterMap.mpr ⟨o, ho, low⟩, rfl⟩) ?_
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨p, hp, low'⟩ := part hw
    rcases apart o ho p hp with rfl | ⟨ne, _, _⟩
    · exact .inl (by rw [Option.some.inj (low.symm.trans low')])
    · exact .inr (congrArg _ ((local' p hp w low').2.2.1 _ ne))
  have strandOff : ∀ s, (∀ o ∈ os, o.site.starter.id ≠ s) → ∀ v : Option (Strand P),
      (Merged ((n.strand? s).map Strand.bare) ((n.lowered os).map fun r => (r.strand? s).map Strand.bare) v ↔
        v = (n.strand? s).map Strand.bare) := by
    intro s hs v
    refine merged_base fun v hv => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨p, hp, low'⟩ := part hw
    exact congrArg _ ((local' p hp w low').2.2.1 _ (Ne.symm (hs p hp)))
  constructor
  · rintro ⟨defined, holds⟩
    refine ⟨fun o ho => ?_, fun x hx => (rootOff x hx).mp (holds.store x),
      fun a ha => (actOff a ha).mp (holds.acts a), holds.gone,
      fun s hs none => (strandOff s none _).mp (holds.strands s hs), holds.members⟩
    obtain ⟨r, low⟩ := Option.isSome_iff_exists.mp (defined o ho)
    exact ⟨r, low, fun x hx => (rootAt o ho r low x hx).mp (holds.store x),
      fun a ha => (actAt o ho r low a ha).mp (holds.acts a),
      (strandAt o ho r low _).mp (holds.strands _ (starter o ho))⟩
  · intro h
    refine ⟨fun o ho => ?_, fun x => ?_, fun a => ?_, h.gone, fun s hs => ?_, h.members⟩
    · obtain ⟨r, low, _⟩ := h.sites o ho
      rw [low]
      rfl
    · by_cases here : ∃ o ∈ os, o.region x
      · obtain ⟨o, ho, hx⟩ := here
        obtain ⟨r, low, roots, _⟩ := h.sites o ho
        exact (rootAt o ho r low x hx).mpr (roots x hx)
      · have off : ∀ o ∈ os, ¬ o.region x := fun o ho hx => here ⟨o, ho, hx⟩
        exact (rootOff x off).mpr (h.roots x off)
    · by_cases here : ∃ o ∈ os, o.actRegion a
      · obtain ⟨o, ho, ha⟩ := here
        obtain ⟨r, low, _, acts, _⟩ := h.sites o ho
        exact (actAt o ho r low a ha).mpr (acts a ha)
      · have off : ∀ o ∈ os, ¬ o.actRegion a := fun o ho ha => here ⟨o, ho, ha⟩
        exact (actOff a off).mpr (h.acts a off)
    · by_cases here : ∃ o ∈ os, o.site.starter.id = s
      · obtain ⟨o, ho, rfl⟩ := here
        obtain ⟨r, low, _, _, same⟩ := h.sites o ho
        exact (strandAt o ho r low _).mpr same
      · have off : ∀ o ∈ os, o.site.starter.id ≠ s := fun o ho e => here ⟨o, ho, e⟩
        exact (strandOff s off _).mpr (h.strands s hs off)

namespace SerialSites

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n : Machine P}

/-- The sites `LevelRelated` gives, with the relation read site by site. -/
theorem sites_of (above : LevelAbove c env J T L n) (related : LevelRelated c env T L m n)
    (ps : List Place) : ∃ os, n.LevelSites c env T L os ∧ m.LevelAt L n os ∧ ∀ o ∈ os, o.Holds c env ps := by
  obtain ⟨_, os, distinct, opens, cover, defined, together, held⟩ := related ps
  have sites : n.LevelSites c env T L os := ⟨distinct, fun o ho => ⟨(opens o ho).1, (opens o ho).2⟩, cover⟩
  exact ⟨os, sites, (relatedByRegion C P Q c env J T L m n os above sites).mp ⟨defined, together⟩, held⟩

end

end SerialSites

end Kernel
