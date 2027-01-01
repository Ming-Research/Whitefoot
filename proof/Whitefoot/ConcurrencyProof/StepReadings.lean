module

public import Whitefoot.ConcurrencyProof.CleanedMachines
public import Whitefoot.ConcurrencyProof.StepCounts

/-!
# The events of a step beside the cleanups

A step that is no cleanup leaves the reading of the events before it as it was
(`Machine.splitCleanup`), and its own events are its strand's own: each
strand's own events grow by those the step makes of it, and the events of the
cleanups stay the same (`after_events`).
-/

@[expose] public section


namespace Kernel
namespace StepReadings

open CleanupOrder CleanupReached CleanedMachines

variable {C P : Type} {a m n : Machine P} {o : ObjId} {es : List Event}

/-! ## Reading events at two machines -/

/-- Both machines read the cleanup of `o` alike. -/
def Agree (m n : Machine P) (o : ObjId) : Prop :=
  m.unshared o = n.unshared o ∧ ∀ p, (m.cleanupObject? p == some o) = (n.cleanupObject? p == some o)

theorem agree_dead {a b : Obj} (ha : m.obj? o = some a) (hb : n.obj? o = some b) (kind : b.kind = a.kind)
    (da : a.live = false) (za : a.handles = 0) (db : b.live = false) (zb : b.handles = 0) : Agree m n o := by
  refine ⟨by simp [Machine.unshared, ha, hb, kind], fun p => ?_⟩
  have one : m.cleanupObject? p = some o ↔ n.cleanupObject? p = some o := by
    constructor
    · intro h
      obtain ⟨c, hc, _, _, place⟩ := ReplayCleanup.cleanup_some h
      have same : a = c := Option.some.inj (ha.symm.trans hc)
      rw [place, ← same, ← kind]
      exact ReplayCleanup.cleanup_clean hb db zb
    · intro h
      obtain ⟨c, hc, _, _, place⟩ := ReplayCleanup.cleanup_some h
      have same : b = c := Option.some.inj (hb.symm.trans hc)
      rw [place, ← same, kind]
      exact ReplayCleanup.cleanup_clean ha da za
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact one

theorem next_agree {owed : Option (ObjId × Bool)} {k : EvKind} (same : ∀ o b, owed = some (o, b) → Agree m n o)
    (ends : ∀ o b, k = .endOfLife o b → Agree m n o) : nextOf m owed k = nextOf n owed k := by
  cases k with
  | endOfLife i b =>
    have un := (ends i b rfl).1
    rcases owed with _ | ⟨x, _ | _⟩ <;> simp only [nextOf, un]
  | access x =>
    rcases owed with _ | ⟨i, _ | _⟩
    · rfl
    · simp only [nextOf, (same i false rfl).2]
    · rfl
  | _ => rcases owed with _ | ⟨x, _ | _⟩ <;> rfl

theorem split_agree : ∀ (es : List Event) (owed : Option (ObjId × Bool)),
    (∀ e ∈ es, ∀ o b, e.kind = .endOfLife o b → Agree m n o) → (∀ o b, owed = some (o, b) → Agree m n o) →
    m.splitCleanup owed es = n.splitCleanup owed es
  | [], _, _, _ => by simp only [Machine.splitCleanup]
  | e :: es, owed, ends, same => by
    have rest := fun e' he => ends e' (List.mem_cons_of_mem e he)
    rw [split_cons, split_cons, next_agree same (ends e List.mem_cons_self)]
    cases next : nextOf n owed e.kind with
    | none =>
      dsimp only
      rw [split_agree es none rest (by simp)]
    | some σ =>
      dsimp only
      rw [split_agree es σ rest ?_]
      intro o b eq
      rcases next_from next with ⟨x, b', hk, rfl⟩ | ⟨x, b', ho, rfl⟩
      · cases eq
        exact ends e List.mem_cons_self _ _ hk
      · cases eq
        exact same _ _ ho

/-! ## Events that are no cleanup's -/

theorem next_dull (un : m.unshared o = false) (owed : Option (ObjId × Bool)) (b : Bool) :
    nextOf m owed (.endOfLife o b) = none := by
  rcases owed with _ | ⟨x, _ | _⟩ <;> simp [nextOf, un]

theorem next_opens {owed : Option (ObjId × Bool)} {k : EvKind} (opens : StepQueue.Opens k)
    (shared : ∀ o b, k = .endOfLife o b → m.unshared o = false)
    (un : ∀ o b, owed = some (o, b) → m.unshared o = true) : nextOf m owed k = none := by
  cases k with
  | endOfLife i b => exact next_dull (shared i b rfl) _ _
  | free _ => exact opens.elim
  | handleEnd _ => exact opens.elim
  | access x =>
    have opens : x.kind = .consume → ∀ o, ¬ IsRoot x.place.root o := opens
    rcases owed with _ | ⟨i, _ | _⟩
    · rfl
    · simp only [nextOf]
      refine ite_eq_right fun both => ?_
      simp only [Bool.and_eq_true, beq_iff_eq] at both
      obtain ⟨ob, found, kind⟩ := unshared_iff.mp (un i false rfl)
      exact opens both.1 i (unshared_root both.2 found kind)
    · rfl
  | _ => rcases owed with _ | ⟨x, _ | _⟩ <;> rfl

theorem split_plain : ∀ es : List Event, (∀ e ∈ es, ∀ o b, e.kind = .endOfLife o b → m.unshared o = false) →
    m.splitCleanup none es = (es, [])
  | [], _ => by simp only [Machine.splitCleanup]
  | e :: es, shared => by
    have none_ : nextOf m none e.kind = none := by
      cases k : e.kind with
      | endOfLife o b => exact next_dull (shared e List.mem_cons_self o b k) _ _
      | _ => rfl
    rw [split_cons, none_]
    simp only [split_plain es fun e' he => shared e' (List.mem_cons_of_mem _ he)]

/-- Events the first of which belongs to no cleanup before it, and none of
which ends the life of a frozen or one-word object, are the strand's own. -/
theorem split_more (open_ : ∀ e, es.head? = some e → StepQueue.Opens e.kind)
    (shared : ∀ e ∈ es, ∀ o b, e.kind = .endOfLife o b → m.unshared o = false) :
    ∀ (old : List Event) (owed : Option (ObjId × Bool)), (∀ o b, owed = some (o, b) → m.unshared o = true) →
      m.splitCleanup owed (old ++ es) = ((m.splitCleanup owed old).1 ++ es, (m.splitCleanup owed old).2)
  | [], owed, un => by
    cases es with
    | nil => simp [Machine.splitCleanup]
    | cons e es =>
      have none_ := next_opens (open_ e rfl) (shared e List.mem_cons_self) un
      have rest := split_plain es fun e' he => shared e' (List.mem_cons_of_mem _ he)
      rw [List.nil_append, split_cons, none_]
      simp [rest, Machine.splitCleanup]
  | e :: old, owed, un => by
    rw [List.cons_append, split_cons, split_cons]
    cases next : nextOf m owed e.kind with
    | none => simp only [split_more open_ shared old none (by simp), List.cons_append]
    | some σ =>
      have rest := split_more open_ shared old σ (by
        intro o b eq
        rcases next_from next with ⟨x, b', hk, rfl⟩ | ⟨x, b', ho, rfl⟩
        · cases eq
          cases un' : m.unshared o with
          | true => rfl
          | false =>
            rw [hk, next_dull un'] at next
            cases next
        · cases eq
          exact un _ _ ho)
      simp only [rest]

/-! ## The step -/

/-- Names whose lists are empty add nothing. -/
theorem flat_more {f : StrandId → List EvKind} (k : EvKind) {T T' : List StrandId} (nd : T.Nodup) (nd' : T'.Nodup)
    (sub : ∀ x ∈ T, x ∈ T') (none_ : ∀ x, x ∉ T → f x = []) :
    (T'.flatMap f).count k = (T.flatMap f).count k := by
  have out : ∀ x ∈ T'.filter (fun x => !T.contains x), x ∉ T := fun x hx => by
    simpa using (List.mem_filter.mp hx).2
  have perm : T'.Perm (T ++ T'.filter fun x => !T.contains x) := by
    refine (List.perm_ext_iff_of_nodup nd' (List.nodup_append.mpr ⟨nd, nd'.sublist List.filter_sublist, ?_⟩)).mpr ?_
    · intro x hx y hy e
      exact out y hy (e ▸ hx)
    · intro x
      rw [List.mem_append, List.mem_filter]
      constructor
      · intro h
        by_cases old : x ∈ T
        · exact .inl old
        · exact .inr ⟨h, by simpa using old⟩
      · rintro (h | h)
        · exact sub x h
        · exact h.1
  have empty : (T'.filter fun x => !T.contains x).flatMap f = [] :=
    List.flatMap_eq_nil_iff.mpr fun x hx => none_ x (out x hx)
  rw [flat_perm k perm, List.flatMap_append, List.count_append, empty, List.count_nil, Nat.add_zero]

theorem no_events {t : Array Event} {x : StrandId} (no : x ∉ (t.toList.map (·.strand)).eraseDups) :
    strandEvents t x = [] := by
  refine List.filter_eq_nil_iff.mpr fun e he own => no ?_
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨e, he, source_strand (by simpa using own)⟩

/-- Each object's number is below its origin's count of creations. -/
theorem numbered (h : Sound a) {ob : Obj} (found : a.obj? o = some ob) : o.2 < (a.counts o.1).creations := by
  unfold Machine.obj? at found
  obtain ⟨z, hz, _⟩ := Option.map_eq_some_iff.mp found
  have e : z.1 = o := by simpa using List.find?_some hz
  exact e ▸ h.safe.bound z.1 z.2 (List.mem_of_find?_eq_some hz)

/-- An object that exists keeps its walk. -/
theorem walk_kept [Code C P] {c : C} {env : Env} {src : StepSource} (h : Sound a) (step : stepAt c env a src = some n)
    {ob : Obj} (found : a.obj? o = some ob) : n.walk? o = a.walk? o := by
  have told := ((FrameReads.toldWalk c env src.concerns).source (FrameReads.toldHost src.concerns)
    ⟨FrameStep.Rel.refl h.frame, FrameReads.Told.refl h.frame.record fun _ _ ho => numbered h ho⟩ step).2
  exact (told.objects o ob found).2

/-- The events `es` of a step that is no cleanup, their window records left out,
are its strand's own. -/
theorem after_events [Code C P] {c : C} {env : Env} {src : StepSource} (rec : a.record = true)
    (inv : OtherStep.Inv a)
    (lives : ∀ (s : StrandId), ∀ e ∈ strandEvents a.trace s, ∀ (o : ObjId) (toClose : Bool),
      e.kind = .endOfLife o toClose → ∃ ob, a.obj? o = some ob ∧ ob.live = false)
    (step : stepAt c env a src = some n) (open_ : src ≠ .terminate) (head : a.sourceCleans src = false)
    (tr : n.trace.toList = a.trace.toList ++ es) :
    (∀ s, n.ownEvents s = a.ownEvents s ++ unrecorded (es.filter fun e => e.source == .strand s)) ∧
      ∀ k, n.cleanupEvents.count k = a.cleanupEvents.count k := by
  obtain ⟨es', tr', first, ends, b, by_⟩ := StepQueue.plain step rec inv open_ head
  obtain rfl : es' = es := List.append_cancel_left (tr'.symm.trans tr)
  have life := (inv.step step).life
  have agree : ∀ s, ∀ e ∈ strandEvents a.trace s, ∀ o r, e.kind = .endOfLife o r → Agree n a o := by
    intro s e he o r kind
    obtain ⟨ob, found, dead⟩ := lives s e he o r kind
    have zero := inv.dead o ob found dead
    have p := life o
    rw [found] at p
    cases hn : n.obj? o with
    | none =>
      rw [hn] at p
      exact p.elim
    | some b =>
      rw [hn] at p
      have p : b.kind = ob.kind ∧ (ob.handles = 0 → b.handles = 0) ∧ (ob.live = false → b.live = false) ∧
        (b.live = false → ob.live = false ∨ ob.handles = 0) := p
      exact agree_dead hn found p.1.symm (p.2.2.1 dead) (p.2.1 zero) dead zero
  have shared : ∀ e ∈ es', ∀ o r, e.kind = .endOfLife o r → n.unshared o = false := by
    intro e he o r kind
    obtain ⟨ob, found, k⟩ := ends e he o r kind
    rw [unshared_kept life found]
    simp [Machine.unshared, found, k]
  -- One strand, or the host, makes all the step's events.
  obtain ⟨τ, own⟩ : ∃ τ, ∀ e ∈ es', e.strand = τ := by
    have new : stepEvents a n = es' := StepCounts.stepEvents_append tr'
    rcases StepEvents.after step with ⟨_, _, made⟩ | ⟨_, _, only⟩
    · exact ⟨src.concerns, fun e he => (made.log.events (new ▸ he)).1⟩
    · exact ⟨[], fun e he => (only e (new ▸ he)).1⟩
  have cut : ∀ s, (es'.filter fun e => e.source == .strand s) = es' ∨
      (es'.filter fun e => e.source == .strand s) = [] := by
    intro s
    cases b with
    | true =>
      refine .inr (List.filter_eq_nil_iff.mpr fun e he => ?_)
      simpa using source_host (by_ e he) s
    | false =>
      have src' : ∀ e ∈ es', e.source = .strand τ := by
        intro e he
        unfold Event.source
        rw [by_ e he, own e he]
        rfl
      by_cases same : τ = s
      · refine .inl (List.filter_eq_self.mpr fun e he => ?_)
        rw [src' e he, same]
        exact beq_self_eq_true _
      · refine .inr (List.filter_eq_nil_iff.mpr fun e he => ?_)
        rw [src' e he]
        simpa using same
  have reads : ∀ s, n.splitCleanup none (unrecorded (strandEvents n.trace s)) =
      ((a.splitCleanup none (unrecorded (strandEvents a.trace s))).1 ++
          unrecorded (es'.filter fun e => e.source == .strand s),
        (a.splitCleanup none (unrecorded (strandEvents a.trace s))).2) := by
    intro s
    have split : unrecorded (strandEvents n.trace s) =
        unrecorded (strandEvents a.trace s) ++ unrecorded (es'.filter fun e => e.source == .strand s) := by
      unfold strandEvents
      rw [tr', List.filter_append, unrecorded_append]
    have opens : ∀ e, (unrecorded (es'.filter fun e => e.source == .strand s)).head? = some e →
        StepQueue.Opens e.kind := by
      intro e he
      rcases cut s with all | none_
      · rw [all] at he
        exact first e he
      · rw [none_] at he
        cases he
    have ends : ∀ e ∈ unrecorded (es'.filter fun e => e.source == .strand s), ∀ o b,
        e.kind = .endOfLife o b → n.unshared o = false := by
      intro e he o r kind
      obtain ⟨e', he', kind'⟩ := kind_of_unrecorded he kind (by simp)
      exact shared e' (List.mem_filter.mp he').1 o r kind'
    have dead : ∀ e ∈ unrecorded (strandEvents a.trace s), ∀ o r, e.kind = .endOfLife o r → Agree n a o := by
      intro e he o r kind
      obtain ⟨e', he', kind'⟩ := kind_of_unrecorded he kind (by simp)
      exact agree s e' he' o r kind'
    rw [split, split_more opens ends _ none (by simp), split_agree _ none dead (by simp)]
  refine ⟨fun s => ?_, fun k => ?_⟩
  · have h := congrArg Prod.fst (reads s)
    exact h
  have same : (fun s => (n.splitCleanup none (unrecorded (strandEvents n.trace s))).2) =
      fun s => (a.splitCleanup none (unrecorded (strandEvents a.trace s))).2 := funext fun s => by
    have h := congrArg Prod.snd (reads s)
    exact h
  unfold Machine.cleanupEvents
  rw [same]
  have nodup := fun l : List StrandId => SelectProof.nodup_eraseDups l.length l (Nat.le_refl _)
  refine flat_more k (nodup _) (nodup _) (fun x hx => ?_) fun x no => ?_
  · rw [List.mem_eraseDups] at hx ⊢
    rw [tr', List.map_append]
    exact List.mem_append_left _ hx
  · show (a.splitCleanup none (unrecorded (strandEvents a.trace x))).2 = []
    rw [no_events no]
    simp only [unrecorded_nil, Machine.splitCleanup]

end StepReadings
end Kernel
