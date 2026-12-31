module

public import Whitefoot.ChapterSetting
public import Whitefoot.ObligationProblem.FactProof
public import Whitefoot.ObligationProblem.Derives
public import Whitefoot.StateProof.ReadMap.Norm

/-!
# Completeness of the two measure walks

Each first visit spends its cell's allowance. A repeated key still takes
one queue step, charged where that occurrence was enqueued. A selection
in a subscript can itself have links, so the initial allowance covers its
base as well as the base of the enclosing selection.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open StateProof RelSubst

namespace Work

def Closed (ts : List Term) : Prop :=
  ∀ u m, Term.measure u m ∈ ts → EntryNormal u ∧ u.formedReads ⊆ ts

theorem Closed.append {xs ys : List Term} (a : Closed xs) (b : Closed ys) : Closed (xs ++ ys) := by
  intro u m h
  rcases List.mem_append.mp h with l | r
  · exact ⟨(a u m l).1, fun _ mem => List.mem_append_left _ ((a u m l).2 mem)⟩
  · exact ⟨(b u m r).1, fun _ mem => List.mem_append_right _ ((b u m r).2 mem)⟩

mutual
theorem formed : ∀ t : Term, EntryNormal t → Closed t.formedReads
  | .lit .., _ | .flt .., _ | .name _, _ | .entry _, _ => by simp [Closed, Term.formedReads]
  | .field t _, h | .payload t _ _, h | .deref t, h =>
    (formed t h).append (by simp [Closed])
  | .index t i, h => ((formed t h.1).append (formed i h.2)).append (by simp [Closed])
  | .measure t m, h => by
    intro u k mem
    rw [Term.formedReads] at mem ⊢
    rcases List.mem_append.mp mem with prev | last
    · obtain ⟨normal, sub⟩ := formed t h u k prev
      exact ⟨normal, fun _ h' => List.mem_append_left _ (sub h')⟩
    · cases List.mem_singleton.mp last
      exact ⟨h, fun _ h' => List.mem_append_left _ h'⟩
  | .row _ _ args, h => formedTs args h
  | .add a b, h | .sub a b, h | .mul a b, h => (formed a h.1).append (formed b h.2)

theorem formedTs : ∀ ts : Terms, EntryNormalTs ts → Closed ts.formedReads
  | .nil, _ => by simp [Closed, Terms.formedReads]
  | .cons t r, h => (formed t h.1).append (formedTs r h.2)
end

theorem nested {t u : Term} (h : u ∈ measureBases t) : measureBases u ⊆ measureBases t := by
  simp only [measureBases, List.mem_cons, List.mem_map] at h
  have norm : EntryNormal t.norm := normal_normAt false t
  have aux : u = t ∨ (EntryNormal u ∧ u.formedReads ⊆ t.reads) := by
    rcases h with rfl | rfl | ⟨p, hp, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨norm, fun _ mem => mem⟩
    · exact .inr (formed t.norm norm _ _ (measuresIn_mem hp))
  rcases aux with rfl | ⟨normal, sub⟩
  · exact fun _ mem => mem
  have eq : u.norm = u := ReadMapProof.norm_of_normal u normal
  intro a ha
  simp only [measureBases, List.mem_cons, List.mem_map, eq] at ha ⊢
  rcases ha with rfl | rfl | ⟨p, hp, rfl⟩
  · exact h
  · exact h
  · have mem := measuresIn_mem hp
    rw [Term.reads, eq] at mem
    exact .inr (.inr ⟨p, List.mem_filterMap.mpr ⟨_, sub mem, rfl⟩, rfl⟩)

theorem distinct (t : Term) (ts seen : List Term) (mem : t ∈ seen ∨ t ∈ ts) :
    t ∈ ts.foldl (fun acc u => if acc.any (·.beq u) then acc else u :: acc) seen := by
  induction ts generalizing seen with
  | nil => exact mem.resolve_right (by simp)
  | cons u ts ih =>
    rw [List.foldl_cons]
    apply ih
    rw [List.mem_cons] at mem
    split
    · next dup =>
      obtain ⟨a, ha, he⟩ := List.any_eq_true.mp dup
      have e := rel_term_beq_eq _ _ he
      rcases mem with old | rfl | later
      · exact .inl old
      · exact .inl (e ▸ ha)
      · exact .inr later
    · rw [List.mem_cons]
      exact mem.elim (fun old => .inl (.inr old)) (Or.imp_left Or.inl)

variable {σ : StateSetting}

def Covers (visit : MeasureKey → Tr σ (MeasureVisit σ)) (bases : List Term)
    (seen : List MeasureKey) (pool : List (MeasureKey × Nat)) : Prop :=
  ∀ p : MeasureKey, p.1 ∈ bases → p ∉ seen → ∀ v, visit p = .ok v → v.next ≠ [] →
    ∃ k, (p, k) ∈ pool ∧ v.next.length ≤ k

theorem spend {visit : MeasureKey → Tr σ (MeasureVisit σ)} {bases : List Term}
    (step : ∀ p v, visit p = .ok v → p.1 ∈ bases → ∀ q ∈ v.next, q.1 ∈ bases) :
    ∀ n seen todo visits pool, measureClosure visit n seen todo = .ok visits →
      (∀ p ∈ todo, p.1 ∈ bases) → Covers visit bases seen pool →
      enqueued visits ≤ (pool.map Prod.snd).sum
  | 0, _, _, _, _, h, _, _ => by cases h; exact Nat.zero_le _
  | _ + 1, _, [], _, _, h, _, _ => by cases h; exact Nat.zero_le _
  | n + 1, seen, p :: todo, visits, pool, h, seed, cover => by
    unfold measureClosure at h
    have rest := fun q (hq : q ∈ todo) => seed q (List.mem_cons_of_mem _ hq)
    split at h
    · exact spend step n seen todo visits pool h rest cover
    · next fresh =>
      obtain ⟨v, hv, h⟩ := bind_ok h
      obtain ⟨tail, ht, h⟩ := bind_ok h
      cases pure_ok h
      have hp := seed p List.mem_cons_self
      have unseen : p ∉ seen := fun mem => fresh (List.any_eq_true.mpr
        ⟨p, mem, Bool.and_eq_true_iff.mpr ⟨term_beq_refl _, by simp⟩⟩)
      have more : ∀ q ∈ todo ++ v.next, q.1 ∈ bases :=
        fun q hq => (List.mem_append.mp hq).elim (rest q) (step p v hv hp q)
      have count : enqueued ((p, v) :: tail) = v.next.length + enqueued tail := by
        simp only [enqueued, List.flatMap_cons, List.length_append]
      rw [count]
      by_cases empty : v.next = []
      · rw [empty, List.length_nil, Nat.zero_add]
        exact spend step n _ _ _ pool ht more fun q hq new =>
          cover q hq (fun mem => new (List.mem_cons_of_mem _ mem))
      obtain ⟨k, mem, le⟩ := cover p hp unseen v hv empty
      obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
      have left : Covers visit bases (p :: seen) (before ++ after) := by
        intro q hq new w hw ne
        obtain ⟨j, slot, cost⟩ := cover q hq (fun m => new (List.mem_cons_of_mem _ m)) w hw ne
        refine ⟨j, ?_, cost⟩
        simp only [List.mem_append, List.mem_cons] at slot ⊢
        rcases slot with old | eq | later
        · exact .inl old
        · cases eq; exact False.elim (new List.mem_cons_self)
        · exact .inr later
      have bound := spend step n _ _ _ _ ht more left
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at bound ⊢
      omega

theorem append (xs ys : List Term) :
    measuresIn (xs ++ ys) = measuresIn xs ++ measuresIn ys := List.filterMap_append

theorem operand (t : Term) (m : String) :
    measuresIn (Term.measure t m).reads = measuresIn t.reads ++ [(t.norm, m)] := by
  change measuresIn (t.reads ++ [.measure t.norm m]) = _
  rw [append]
  rfl

theorem literal (b : Nat) (s : Bool) (z : Int) :
    measuresIn (Term.lit b s z).reads = [] := rfl

def Within (t : Term) (xs : List MeasureKey) : Prop := ∀ p ∈ xs, p.1 ∈ measureBases t

theorem within_append (t : Term) (xs ys : List MeasureKey) :
    Within t (xs ++ ys) ↔ Within t xs ∧ Within t ys := by
  simp [Within, or_imp, forall_and]

theorem within_reads (t : Term) : Within t (measuresIn t.reads) :=
  fun p mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, mem, rfl⟩))

theorem within_one (t : Term) (m : String) : Within t [(t.norm, m)] := by
  intro p mem
  cases List.mem_singleton.mp mem
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem within_nil (t : Term) : Within t [] := by simp [Within]

theorem links (t : Term) (m : String) (l : MeasureLink) :
    let xs := measuresIn ((l.relations t (.measure t m)).flatMap Rel.reads)
    Within t xs ∧ xs.length = linkCount l * 2 * ((measuresIn t.reads).length + 1) := by
  have nil : measuresIn [] = [] := rfl
  cases l <;>
    simp only [MeasureLink.relations, List.flatMap_cons, List.flatMap_nil, Rel.reads,
      append, operand, literal, nil, within_append, within_one, within_reads, within_nil,
      List.length_append, List.length_cons, List.length_nil, linkCount, true_and]
  all_goals omega

theorem single (t : Term) (m : String) (c : Nat) :
    Within t (measuresIn (((Term.measure t m).reads ++ (Term.lit 64 false c).reads) ++ [])) := by
  simp only [List.append_nil, append, operand, literal, within_append, within_reads, within_one, and_self]

theorem cell (t : Term) (m : String) (cells : List MeasureCell) (cap : Option Nat) (c : MeasureCell) :
    Within t (measuresIn ((c.facts cells cap (.measure t m)).flatMap Rel.reads)) := by
  cases c <;> cases cap <;> simp only [MeasureCell.facts]
  all_goals try split
  all_goals first
    | exact within_nil _
    | exact single t m _

variable (I : ChapterInput)

theorem declared (ty : MT) (t : Term) (m : String) (link : Bool)
    (ne : I.chapterSetting.readFacts link ty m t (.measure t m) ≠ []) :
    m ∈ I.chapterSetting.partMeasures ty := by
  cases ty with
  | owned a =>
    change (if link then I.measureFacts (.owned a) m (.measure t m) ++
      (I.measureLink (.owned a) m).relations t (.measure t m)
      else I.measureFacts (.owned a) m (.measure t m)) ≠ [] at ne
    by_cases ready : I.measureReady a = true
    case neg => simp [ChapterInput.measureFacts, ChapterInput.measureLink, ready, MeasureLink.relations] at ne
    cases found : I.measureCell (.owned a) m with
    | none => simp [ChapterInput.measureFacts, ChapterInput.measureLink, ready, found, MeasureLink.relations] at ne
    | some c =>
      apply List.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · have name : c.name = m := by
          change (measuresOf I.inv a).find? (·.name == m) = some c at found
          simpa using List.find?_some found
        rw [← name]
        cases c <;> simp [MeasureCell.name]
        simp [ChapterInput.measureFacts, ChapterInput.measureLink, ready, found,
          MeasureLink.relations, MeasureCell.facts] at ne
      · change ((I.measureCell (.owned a) m).isSome && I.measureReady a) = true
        exact Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.mpr ⟨c, found⟩, ready⟩
  | _ => cases link <;> exact False.elim (ne rfl)

theorem chapter (ty : MT) (t : Term) (m : String) (link : Bool) :
    let xs := measuresIn ((I.chapterSetting.readFacts link ty m t (.measure t m)).flatMap Rel.reads)
    Within t xs ∧ xs.length ≤ measureCost I.chapterSetting ty t m := by
  have lit : Within t (measuresIn ((I.chapterSetting.measureFacts ty m t (.measure t m)).flatMap Rel.reads)) := by
    change Within t (measuresIn ((I.measureFacts ty m (.measure t m)).flatMap Rel.reads))
    cases ty with
    | owned a =>
      simp only [ChapterInput.measureFacts]
      split
      case isFalse => exact within_nil _
      cases I.measureCell (.owned a) m with
      | none => exact within_nil _
      | some c => exact cell t m _ _ c
    | _ => exact within_nil _
  cases link
  · exact ⟨lit, Nat.le_add_right _ _⟩
  · simp only [StateSetting.readFacts, ite_true, StateSetting.fullMeasureFacts, List.flatMap_append,
      append, within_append, List.length_append, measureCost]
    obtain ⟨ok, eq⟩ := links t m (I.chapterSetting.measureLink ty m)
    exact ⟨⟨lit, ok⟩, Nat.le_of_eq (congrArg (_ + ·) eq)⟩

def Produces (base : Term → Option MT)
    (visit : MeasureKey → Tr I.chapterSetting (MeasureVisit I.chapterSetting)) : Prop :=
  ∀ p v, visit p = .ok v → v.rels ≠ [] →
    ∃ ty link, base p.1 = some ty ∧
      v.rels = I.chapterSetting.readFacts link ty p.2 p.1 (.measure p.1 p.2)

theorem bound {base : Term → Option MT}
    {visit : MeasureKey → Tr I.chapterSetting (MeasureVisit I.chapterSetting)}
    (prod : Produces I base visit) {todo visits}
    (walk : measureClosure visit (measureWork I.chapterSetting base todo) [] todo = .ok visits) :
    todo.length + enqueued visits ≤ measureWork I.chapterSetting base todo := by
  let bases := todo.flatMap fun p => measureBases p.1
  have active : ∀ p v, visit p = .ok v → v.next ≠ [] →
      Within p.1 v.next ∧ ∃ ty, base p.1 = some ty ∧ p.2 ∈ I.chapterSetting.partMeasures ty ∧
        v.next.length ≤ measureCost I.chapterSetting ty p.1 p.2 := by
    intro p v hv more
    have ne : v.rels ≠ [] := by
      intro empty
      apply more
      rw [MeasureVisit.next, empty]
      rfl
    obtain ⟨ty, link, hty, rels⟩ := prod p v hv ne
    rw [rels] at ne
    obtain ⟨ok, le⟩ := chapter I ty p.1 p.2 link
    rw [MeasureVisit.next, rels]
    exact ⟨ok, ty, hty, declared I ty p.1 p.2 link ne, le⟩
  unfold measureWork
  apply Nat.add_le_add_left
  refine spend (bases := bases) ?step _ _ _ _ _ walk ?seed ?cover
  case seed => exact fun p mem => List.mem_flatMap.mpr ⟨p, mem, List.mem_cons_self⟩
  case cover =>
    intro p hp _ v hv more
    obtain ⟨ty, hty, hm, le⟩ := (active p v hv more).2
    refine ⟨_, List.mem_flatMap.mpr ⟨p.1, distinct p.1 bases [] (.inr hp), ?_⟩, le⟩
    rw [hty]
    exact List.mem_map.mpr ⟨p.2, hm, rfl⟩
  case step =>
    intro p v hv hp q hq
    obtain ⟨a, ha, inside⟩ := List.mem_flatMap.mp hp
    have more : v.next ≠ [] := fun e => by rw [e] at hq; cases hq
    exact List.mem_flatMap.mpr ⟨a, ha, nested inside ((active p v hv more).1 q hq)⟩

theorem held_ok (base : Term → Option MT) :
    ∀ n seen todo, ∃ visits, measureClosure (heldMeasureVisit I.chapterSetting base) n seen todo = .ok visits
  | 0, _, _ => ⟨[], rfl⟩
  | _ + 1, _, [] => ⟨[], rfl⟩
  | n + 1, seen, p :: todo => by
    unfold measureClosure
    split
    · exact held_ok base n seen todo
    · have ok : ∃ v, heldMeasureVisit I.chapterSetting base p = .ok v := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ := ok
      obtain ⟨tail, ht⟩ := held_ok base n (p :: seen) (todo ++ v.next)
      rw [hv]
      change ∃ visits, (measureClosure (heldMeasureVisit I.chapterSetting base) n (p :: seen)
        (todo ++ v.next) >>= fun rest => pure ((p, v) :: rest)) = .ok visits
      rw [ht]
      exact ⟨_, rfl⟩

end Work

variable {σ : StateSetting}

/-- Reachability follows the actual producer in one fixed scope. -/
inductive MeasureReachable (visit : MeasureKey → Tr σ (MeasureVisit σ)) (todo : List MeasureKey) :
    MeasureKey → Prop where
  | seed {p} : p ∈ todo → MeasureReachable visit todo p
  | next {p q v} : MeasureReachable visit todo p → visit p = .ok v → q ∈ v.next →
      MeasureReachable visit todo q

def MeasureComplete (visit : MeasureKey → Tr σ (MeasureVisit σ)) (todo : List MeasureKey)
    (n : Nat) (visits : List (MeasureKey × MeasureVisit σ)) : Prop :=
  todo.length + enqueued visits ≤ n ∧
    ∀ p, MeasureReachable visit todo p → p ∈ visits.map Prod.fst

theorem measureComplete_of_bound {visit : MeasureKey → Tr σ (MeasureVisit σ)} {todo n visits}
    (walk : measureClosure visit n [] todo = .ok visits)
    (le : todo.length + enqueued visits ≤ n) : MeasureComplete visit todo n visits := by
  refine ⟨le, ?_⟩
  have closed := closure_complete n [] todo visits walk le
  intro p hp
  induction hp with
  | seed mem => exact (closed _ (List.mem_append_left _ mem)).resolve_left (by simp)
  | next _ hv mem ih =>
    obtain ⟨item, inside, rfl⟩ := List.mem_map.mp ih
    have same := (closure_valued (fun _ => True) (fun _ _ _ _ _ _ => trivial)
      n [] todo visits walk (fun _ _ => trivial) item inside).1
    rw [same] at hv
    cases hv
    exact (closed _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨item, inside, mem⟩))).resolve_left (by simp)

variable (I : ChapterInput)

/-- Translation may ask for another key. Every successful attempt, including
a retry, reaches the whole closure for its own environment and context. -/
theorem allMeasures_complete (E : Env I.chapterSetting) (C : Ctx) (todo : List MeasureKey)
    {visits} (walk : allMeasures E C todo = .ok visits) :
    MeasureComplete (visitMeasure E C) todo
      (measureWork I.chapterSetting (typeOf I.chapterSetting.toRelSetting (E.typeName C)) todo) visits := by
  apply measureComplete_of_bound walk
  refine Work.bound I ?_ walk
  intro p v hv ne
  obtain ⟨u, m⟩ := p
  have rels := (visit_spec hv).2
  unfold measureRels at rels
  dsimp only at rels
  split at rels
  · exact False.elim (ne rels)
  · exact False.elim (ne rels)
  · next ty h1 h2 hty => exact ⟨ty, v.result.any (·.typed), hty, rels⟩
  · exact False.elim (ne rels)

/-- In particular this applies to heldType at any binder and guard list.
All returned relations are taken from this complete walk. -/
theorem heldMeasures_complete (base : Term → Option MT) (ts : List Term) :
    let todo := measuresIn ts
    let visit := heldMeasureVisit I.chapterSetting base
    let n := measureWork I.chapterSetting base todo
    ∃ visits, measureClosure visit n [] todo = .ok visits ∧ MeasureComplete visit todo n visits ∧
      heldMeasures I.chapterSetting base ts = visits.flatMap (fun item => item.2.rels) := by
  obtain ⟨visits, walk⟩ := Work.held_ok I base
    (measureWork I.chapterSetting base (measuresIn ts)) [] (measuresIn ts)
  refine ⟨visits, walk, measureComplete_of_bound walk (Work.bound I ?_ walk), ?_⟩
  · intro p v hv ne
    unfold heldMeasureVisit at hv
    cases hv
    cases h : base p.1 with
    | none => simp [h] at ne
    | some ty =>
      by_cases has : I.chapterSetting.hasMeasure ty p.2 = true
      · exact ⟨ty, true, rfl, by simp [has, StateSetting.readFacts]⟩
      · simp [h, has] at ne
  · simp only [heldMeasures, walk]

end Kernel.ObligationProblem
