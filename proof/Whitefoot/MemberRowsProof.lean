module

public import Whitefoot.MemberRows
public import Whitefoot.CopyNames
public import Whitefoot.Realize
public import Whitefoot.OwnProofs.Store

/-!
# What the rows of a member keep of the source's

A member's row is the source's with names moved to the activations they belong
to (`MemberAt.row`), so what holds of every control the source's row can end
with holds of the member's, once it holds of the control moved
(`MemberAt.row_finishes`, `MemberAt.row_ends`), and a row that names no
member's copy of a cell still names none (`MemberAt.row_plain`).
-/

@[expose] public section


namespace Kernel.MemberAt

variable (w : MemberAt) (own : ActId)

theorem row_finishes {Q Q' : Control SourcePt → Prop} (keep : ∀ c, Q c → Q' (w.control own c))
    {row : Row SourcePt} (h : RowFinishes Q row) : RowFinishes Q' (w.row own row) := by
  induction h with
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | write p v n _ ih => exact .write _ _ _ ih
  | claim p u k _ ih => exact .claim _ _ _ ih
  | outside why => exact .outside why
  | finish c hc =>
    cases c
    case tail => exact .outside _
    all_goals exact .finish _ (keep _ hc)

theorem row_ends {K K' : Control SourcePt → Prop} {out : String → Prop} (keep : ∀ c, K c → K' (w.control own c))
    (tail : out whyTail) {row : Row SourcePt} (h : RowEnds K out row) : RowEnds K' out (w.row own row) := by
  induction h with
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | write p v n _ ih => exact .write _ _ _ ih
  | claim p u k _ ih => exact .claim _ _ _ ih
  | outside why hw => exact .outside why hw
  | finish c hc =>
    cases c
    case tail => exact .outside _ tail
    all_goals exact .finish _ (keep _ hc)

/-! ## The last step -/

/-- A member's last step returns. -/
theorem handBack_finishes {Q : Control SourcePt → Prop} (ret : Q (.ret [])) : RowFinishes Q (w.handBack own) := by
  have each : ∀ names, RowFinishes Q (Row.handBackEach (P := SourcePt) own (w.owner own) names) := by
    intro names
    induction names with
    | nil => exact .finish _ ret
    | cons n names ih =>
      unfold Row.handBackEach
      refine .read _ _ fun h => ?_
      split
      · exact ih
      · exact .write _ _ _ ih
  exact each _

theorem handBack_ends {K : Control SourcePt → Prop} {out : String → Prop} (ret : K (.ret [])) :
    RowEnds K out (w.handBack own) := by
  have each : ∀ names, RowEnds K out (Row.handBackEach (P := SourcePt) own (w.owner own) names) := by
    intro names
    induction names with
    | nil => exact .finish _ ret
    | cons n names ih =>
      unfold Row.handBackEach
      refine .read _ _ fun h => ?_
      split
      · exact ih
      · exact .write _ _ _ ih
  exact each _

/-! ## Rows that name no copy -/

/-- A member's last step names no copy: it passes over a name a copy has. -/
theorem handBack_plain : RowPlain (w.handBack own) := by
  have each : ∀ names : List String, (∀ n ∈ names, (Place.binding own n).outsideCopies = true) →
      RowPlain (Row.handBackEach (P := SourcePt) own (w.owner own) names) := by
    intro names
    induction names with
    | nil => exact fun _ => .finish rfl rfl (fun _ mem => by cases mem)
    | cons n names' ih =>
      intro names
      have out := names n List.mem_cons_self
      have rest := ih fun x hx => names x (List.mem_cons_of_mem _ hx)
      unfold Row.handBackEach
      refine .read out fun h plain => ?_
      split
      · exact rest
      · refine .write out plain (fun _ => ?_) rest
        -- The next row reads the next binding or returns without a value.
        cases names' <;> exact True.intro
  exact each _ fun n hn => (List.mem_filter.mp hn).2

theorem place_outside (p : Place) : (w.place own p).outsideCopies = p.outsideCopies := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a n =>
    simp only [place]
    split <;> rfl
  | _ => rfl

private theorem places_plain {ps : List Place} (h : ∀ p ∈ ps, p.outsideCopies = true) :
    ∀ p ∈ ps.map (w.place own), p.outsideCopies = true := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [place_outside]
  exact h q hq

/-- Relocation can change the activation of a binding, but never its
name or the path within that binding. -/
theorem place_open {p : Place} (h : p.Open) : (w.place own p).Open := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a n =>
    simp only [place]
    split
    · exact ⟨fun _ _ eq => by cases eq; exact h.named a n rfl⟩
    · exact h
  | _ => exact h

private theorem displaced {p : Place} (h : (w.place own p).Displaced) : p.Displaced := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a n =>
    simp only [place] at h
    split at h
    · obtain ⟨⟨b, eq⟩⟩ := h
      cases eq
      exact ⟨⟨a, rfl⟩⟩
    · exact h
  | _ => exact h

private theorem target_open {n : Row SourcePt} (h : n.TargetOpen) : (w.row own n).TargetOpen := by
  cases n with
  | write _ _ _ => exact place_open w own h
  | finish c => cases c <;> exact True.intro
  | _ => exact True.intro

/-- A place a moved value names is one the value names, moved. -/
theorem held_places {h : Held} {p : Place} (hp : p ∈ (w.held own h).places) :
    ∃ q ∈ h.places, p = w.place own q := by
  cases h with
  | owned v =>
    change p ∈ (Held.owned v).places at hp
    rw [FrameReach.owned_places] at hp
    cases hp
  | ref q ks =>
    rcases ref_places.mp hp with rfl | hp
    · exact ⟨q, ref_places.mpr (.inl rfl), rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact ⟨k, ref_places.mpr (.inr hk), rfl⟩
  | range b es ks =>
    rcases range_places.mp hp with hp | rfl | hp
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact ⟨k, range_places.mpr (.inl hk), rfl⟩
    · exact ⟨b.toPlace, range_places.mpr (.inr (.inl rfl)), rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact ⟨k, range_places.mpr (.inr (.inr hk)), rfl⟩

theorem held_plain {h : Held} (plain : h.Plain) : (w.held own h).Plain := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := held_places w own hp
  exact place_open w own (plain q hq)

/-- The names a control binds its arguments to, and a guard's words. -/
def NamesOutside : Control SourcePt → Prop
  | .call _ as _ _ | .start _ as _ _ _ | .tail _ as _ => ∀ a ∈ as, (!a.1.startsWith copyPrefix) = true
  | .overlap ms _ _ => ∀ e ∈ ms, ∀ a ∈ e.2, (!a.1.startsWith copyPrefix) = true
  | .atomicBegin _ h _ => ∀ p ∈ h.words, p.outsideCopies = true
  | _ => True

private theorem outside_iff (c : Control SourcePt) : c.outsideCopies = true ↔
    (∀ p ∈ c.places, p.outsideCopies = true) ∧ (∀ v ∈ c.passes, ∀ p ∈ v.places, p.outsideCopies = true) ∧ NamesOutside c := by
  have parts : ((c.places ++ c.passes.flatMap Held.places).all Place.outsideCopies = true) ↔
      (∀ p ∈ c.places, p.outsideCopies = true) ∧ ∀ v ∈ c.passes, ∀ p ∈ v.places, p.outsideCopies = true := by
    rw [List.all_eq_true]
    constructor
    · intro h
      exact ⟨fun p hp => h p (List.mem_append_left _ hp),
        fun v hv p hp => h p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, hp⟩))⟩
    · rintro ⟨here, passed⟩ p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact here p hp
      · obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp hp
        exact passed v hv p hp
  unfold Control.outsideCopies
  dsimp only
  rw [Bool.and_eq_true, parts, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  cases c <;> simp only [NamesOutside, List.all_eq_true]

/-- So is each place a moved control names. -/
theorem places_moved (c : Control SourcePt) :
    ∀ p ∈ (w.control own c).places, ∃ q ∈ c.places, p = w.place own q := by
  intro p hp
  cases c with
  | goto _ | ret _ | join _ | atomicBegin _ _ _ | atomicEnd _ | endExecution _ _ _ _ => cases hp
  | call _ _ dests _ =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q, hq, rfl⟩
  | tail _ _ rel =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.1, List.mem_map_of_mem hy, rfl⟩
  | start _ _ dest _ _ =>
    cases dest with
    | none => cases hp
    | some d =>
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨d, List.mem_singleton.mpr rfl, rfl⟩
  | joinOne d _ | create _ _ _ d _ | share _ d _ | input d _ =>
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨d, List.mem_singleton.mpr rfl, rfl⟩
  | overlap _ cells _ =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.cell, List.mem_map_of_mem hy, rfl⟩
  | close h d _ =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨h, List.mem_cons_self, rfl⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨d, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  | scopeExit _ rel _ =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.1, List.mem_map_of_mem (List.mem_filter.mp hy).1, rfl⟩
  | host _ _ _ d writes _ =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨d, List.mem_cons_self, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

private theorem args_moved {as : List (String × Held)} {v : Held} (h : v ∈ (w.args own as).map (·.2)) :
    ∃ u ∈ as.map (·.2), v = w.held own u := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨y.2, List.mem_map_of_mem hy, rfl⟩

/-- And each value it passes on is one the control passes on, moved. -/
theorem passes_moved (c : Control SourcePt) :
    ∀ v ∈ (w.control own c).passes, ∃ u ∈ c.passes, v = w.held own u := by
  intro v hv
  cases c with
  | call _ _ _ _ | tail _ _ _ | start _ _ _ _ _ => exact args_moved w own hv
  | ret vs =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact ⟨.owned x, List.mem_map_of_mem hx, rfl⟩
  | overlap ms _ _ =>
    obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, hu, rfl⟩ := args_moved w own hv
    exact ⟨u, List.mem_flatMap.mpr ⟨e, he, hu⟩, rfl⟩
  | _ => cases hv

private theorem argNames_moved {as : List (String × Held)}
    (h : ∀ a ∈ as, (!a.1.startsWith copyPrefix) = true) :
    ∀ a ∈ w.args own as, (!a.1.startsWith copyPrefix) = true := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact h b hb

private theorem names_moved {c : Control SourcePt} (h : NamesOutside c) : NamesOutside (w.control own c) := by
  cases c with
  | call _ _ _ _ | tail _ _ _ | start _ _ _ _ _ => exact argNames_moved w own h
  | overlap ms _ _ =>
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact argNames_moved w own (h x hx)
  | atomicBegin _ _ _ => exact places_plain w own h
  | _ => exact True.intro

theorem control_plain {c : Control SourcePt} (h : c.outsideCopies = true) : (w.control own c).outsideCopies = true := by
  obtain ⟨places, passes, names⟩ := (outside_iff c).mp h
  refine (outside_iff _).mpr ⟨fun p hp => ?_, fun v hv => ?_, names_moved w own names⟩
  · obtain ⟨q, hq, rfl⟩ := places_moved w own c p hp
    rw [place_outside]
    exact places q hq
  · obtain ⟨u, hu, rfl⟩ := passes_moved w own c v hv
    intro p hp
    obtain ⟨q, hq, rfl⟩ := held_places w own hp
    rw [place_outside]
    exact passes u hu q hq

private theorem passes_plain {c : Control SourcePt} (h : ∀ v ∈ c.passes, v.Plain) :
    ∀ v ∈ (w.control own c).passes, v.Plain := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := passes_moved w own c v hv
  exact held_plain w own (h u hu)

theorem row_plain {row : Row SourcePt} (h : RowPlain row) : RowPlain (w.row own row) := by
  induction h with
  | read out _ ih => exact .read (by rw [place_outside]; exact out) ih
  | consume out _ ih => exact .consume (by rw [place_outside]; exact out) ih
  | write out val target _ ih =>
    exact .write (by rw [place_outside]; exact out) (held_plain w own val)
      (fun h => target_open w own (target (displaced w own h))) ih
  | claim out update _ ih =>
    refine .claim (by rw [place_outside]; exact out) (fun old new plain made => ?_) ih
    obtain ⟨v, eq, rfl⟩ := Option.map_eq_some_iff.mp made
    exact held_plain w own (update old v plain eq)
  | outside why => exact .outside why
  | @finish c names inputs values =>
    cases c
    case tail => exact .outside _
    all_goals exact .finish (control_plain w own names) (by first | rfl | exact inputs) (passes_plain w own values)

end Kernel.MemberAt
