module

public import Whitefoot.CallProof.InputLinks
public import Whitefoot.RowReachCode
public import Whitefoot.PremiseFormsProof
public import Whitefoot.DescribeProof.MemberHomes

/-!
# No row names a member's private reference or a word

A place is tame when it lies neither in the binding of a private reference of a
member nor in the word of a one-word cell. Each place a row names leads from a
name in scope, which no private reference has, or from a value the row reads
(`rowAt_reach`). So if the references the entry receives are to tame places,
every reference held later is (`tameHeld`), and no row names a private reference
(`rowsClear`), which `InputSlots.lean` asks for.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel.CallProof.TamePlaces

open RowReaches InputSlots
open InputOperands (Unplaced)

/-- A place in no private reference of a member and in no word. -/
structure Tame (p : Place) : Prop where
  clear : Clear p
  noWord : ∀ o, p.root ≠ .word o

/-- Each reference a machine holds is to tame places. -/
def HoldsTame {P : Type} (m : Machine P) : Prop := ∀ r h, m.store.root? r = some h → RowReaches.Within Tame h

/-! ## Names -/

theorem unplaced_open {x : String} (h : OpenName x) : Unplaced x :=
  h.apart "%arg." (List.mem_cons_of_mem _ (by simp [temporaryStarts]))

private theorem unplaced_append {w : String} (h : ¬ "%arg.".toList <+: w.toList) (k : ¬ w.toList <+: "%arg.".toList)
    (s : String) : Unplaced (w ++ s) := by
  intro p
  rw [String.toList_append] at p
  rcases List.prefix_or_prefix_of_prefix p (List.prefix_append w.toList s.toList) with a | a
  · exact h a
  · exact k a

private theorem unplaced_hidden (x : String) (pos : SPos) : Unplaced (hiddenName x pos) :=
  BinderClosed.binder (Q := Unplaced)
    (unplaced_append (w := "#") (by decide +kernel) (by decide +kernel) x) pos

private theorem unplaced_slot (i : Nat) : Unplaced s!"#list{i}" := by
  show Unplaced (("#list" : String) ++ toString i)
  exact unplaced_append (by decide +kernel) (by decide +kernel) _

private theorem unplaced_displaced : Unplaced displacedName := by
  unfold Unplaced
  decide +kernel

/-- The names of a row at any point of a source are no private reference's. -/
theorem point_unplaced {f : SourceFn} (own : FnNames f) (pos : SPos) : PointNames Unplaced f pos where
  scope _ info e he := unplaced_open ((SourceNames.posInfo_plain own info).scope e he)
  point phase x hx := unplaced_open (SourceNames.pointScope_plain own pos phase x hx)
  here _ h := by
    rcases h with h | ⟨n, rfl⟩
    · exact unplaced_open (binder_open h pos)
    · exact BinderClosed.binder (Q := Unplaced)
        (unplaced_append (w := "#at") (by decide +kernel) (by decide +kernel) (toString n)) pos
  block _ k h := unplaced_open (binder_open h (pos ++ [k]))
  init _ _ _ q _ found := unplaced_open (binder_open (SourceNames.enclosingInit_plain own found) q)

theorem tame_binding {a : ActId} {x : String} (h : Unplaced x) : Tame (Place.binding a x) :=
  ⟨clear_binding h, fun _ eq => (by simp [Place.binding] at eq)⟩

theorem tame_below {p q : Place} (root : q.root = p.root) (h : Tame p) : Tame q :=
  ⟨clear_root root h.clear, fun o => by rw [root]; exact h.noWord o⟩

/-- Moving a name into a member keeps the name. -/
theorem tame_place {w : MemberAt} {act : ActId} {p : Place} (h : Tame p) : Tame (w.place act p) := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a n =>
    unfold MemberAt.place
    dsimp only
    split
    · refine ⟨fun b k eq => ?_, fun _ eq => by cases eq⟩
      obtain ⟨_, name⟩ := Root.binding.inj eq
      exact h.clear a k (congrArg (Root.binding a) name)
    · exact h
  | _ => exact h

/-! ## Rows -/

section Generic

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource} {T : Place → Prop}

/-- A step keeps that every reference held is to places of `T`, when the row it
runs names and passes on only places of `T`. -/
theorem held_step (w : FrameReach.Struct m) (step : stepAt c env m src = some n)
    (given : ∀ x, m.strand? src.concerns = some x → FrameReach.Given c env m x src)
    (straight : ∀ x, m.strand? src.concerns = some x → x.reach.redirect = [])
    (rows : ∀ x f fs, m.strand? src.concerns = some x → x.pending = [] → x.mode = .run → x.frames = f :: fs →
      RowReach T (fun _ => True) true (Code.rowAt c f.point f.act))
    (old : ∀ r h, m.store.root? r = some h → RowReaches.Within T h) :
    ∀ r h, n.store.root? r = some h → RowReaches.Within T h := by
  intro r h found q hq
  have ne : h.places ≠ [] := fun none_ => by rw [none_] at hq; cases hq
  rcases FrameReach.takenWithRows w.inv w.nd w.org step with ⟨_, eq⟩ | ⟨x, _, _, _, _, look, _, more⟩
  · rw [eq] at found
    exact old r h found q hq
  rcases (more (given x look)).1 r h found ne with was | ⟨_, _, _, _, _, _, idle, _, _, _, slot⟩
  · exact old r h was q hq
  obtain ⟨f, fs, t, evs, ctl, frames, mode, ran, how⟩ := slot.fromRow
  obtain ⟨control, quiet, _, _⟩ := (rows x f fs look idle mode frames).run (straight x look) (final := evs)
    (fun p v _ _ _ here => old _ v here) (fun _ _ _ _ _ => trivial) .refl (fun _ _ _ get => get) ran
  rcases how with ⟨r', here⟩ | passed
  · rcases quiet.refs r' h here ne with was | new
    · exact old r' h was q hq
    · exact new q hq
  · exact control.passes h passed q hq

end Generic

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {t j : Nat} {ty : SourceTyping}
  {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {σ : StateSetting} {sp : SourceStateParams σ}
  {bound : List (String × Owned)}

/-- What is known of the names and the saved values at a running frame, for tame
places. -/
theorem supplied (inputs : CalleeRows.Inputs c ty) (fns : SourceNames.Fns c.code.base.source)
    (names : ∀ f ∈ c.code.base.source.fns, FnNamesOf Unplaced f) (run : RunTo c env ms t) (none_ : NoneTaken (ms t))
    (old : ∀ n, n ≤ t → HoldsTame (ms n)) (active : RunningFrame c env (ms t) s st g) :
    Supplied c.code Tame Unplaced g.point g.act where
  under := fun {p} _ h => tame_below (p := p) rfl h
  state _ := ⟨fun _ _ eq => (by cases eq), fun _ eq => (by cases eq)⟩
  constant _ := ⟨fun _ _ eq => (by cases eq), fun _ eq => (by cases eq)⟩
  frozen _ := ⟨fun _ _ eq => (by cases eq), fun _ eq => (by cases eq)⟩
  homed _ h := tame_binding h
  hidden := unplaced_hidden
  slot := unplaced_slot
  displaced := unplaced_displaced
  point _ f _ found _ := point_unplaced (SourceNames.fnOf fns found) _
  members _ _ f p _ found _ _ := point_unplaced (SourceNames.fnOf fns found) p
  used _ _ _ f found n hn := InputOperands.used_unplaced (names f (List.mem_of_find?_eq_some found)) n hn
  cells _ _ x hx := by
    obtain ⟨f, _, q, _, found, _, _, _, e, he, is⟩ := cells_scope hx
    rw [← is]
    exact unplaced_open (SourceNames.scopeAt (SourceNames.fnOf fns found) q e he)
  saved := by
    rintro ⟨x, v⟩ mem
    obtain ⟨_, n, early, z, y, f, there, _, get⟩ := HandBackCaptures.captured inputs run active x v mem
    have reach := there.1
    have straight := (DescribeProof.MemberStacks.located inputs.accepts inputs.formed inputs.texts inputs.once reach
      (none_.before reach (run.reaches (Nat.le_of_lt early) (Nat.le_refl t)))).straight y
        (List.mem_of_find?_eq_some there.2.2.1)
    have direct : y.redirect = [] := (Strand.reach_redirect y).symm.trans straight
    rw [direct] at get
    have whole : (ms n).store.root? (.binding (homeIn g.point.inside g.act x) x) = some v := get
    exact old n (Nat.le_of_lt early) _ v whole
  moved _ _ _ h p hp := tame_place (h p hp)
  back w role n mem _ := by
    have inside : g.point.inside = some w := by simp only [SourcePt.inside, role]
    obtain ⟨f, outside, found, is, scope⟩ := ((HandBackHomes.running inputs run active).2 w inside).1
    have within : n ∈ outside := by
      rw [is] at mem
      unfold boundRefs at mem
      exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1
    have name : Unplaced n := by
      rcases scope with ⟨pi, info, rfl⟩ | ⟨q, pi, _, info, rfl⟩
      · exact unplaced_open ((SourceNames.posInfo_plain (SourceNames.fnOf fns found) info).here n within)
      · exact unplaced_open ((SourceNames.posInfo_plain (SourceNames.fnOf fns found) info).header n within)
    exact ⟨tame_binding name, tame_binding name⟩
  call a _ _ f pi found info x listed := by
    obtain ⟨e, he, is⟩ := memberBindings_scope listed
    have same : Place.binding a x = Place.binding a e.2 := (Held.ref.inj is).1
    rw [same]
    exact tame_binding (unplaced_open ((SourceNames.posInfo_plain (SourceNames.fnOf fns found) info).scope e he))

/-- A running frame's row names only tame places. -/
theorem row_tame (inputs : CalleeRows.Inputs c ty)
    (reads : StateReading c.code.base.source c.code.base.params sp bound) (rd : ReleasesNamed c.code.base.params)
    (fns : SourceNames.Fns c.code.base.source) (run : RunTo c env ms t) (none_ : NoneTaken (ms t))
    (old : ∀ n, n ≤ t → HoldsTame (ms n)) (active : RunningFrame c env (ms t) s st g) {Got : ObjId → Prop} :
    RowReach Tame Got true (Code.rowAt c g.point g.act) := by
  show RowReach Tame Got true (c.code.rowAt g.point g.act)
  exact rowAt_reach reads (run_stands inputs.formed) rd fns
    (supplied inputs fns (fun _ hf => InputOperands.reads_unplaced reads hf) run none_ old active)

/-- **Every reference held before the first overlap is to tame places**, when
the entry's are. -/
theorem tameHeld (inputs : CalleeRows.Inputs c ty)
    (reads : StateReading c.code.base.source c.code.base.params sp bound) (rd : ReleasesNamed c.code.base.params)
    (fns : SourceNames.Fns c.code.base.source) (run : RunTo c env ms t) (none_ : NoneTaken (ms t))
    (given : ∀ j, j < t → ∀ src, stepAt c env (ms j) src = some (ms (j + 1)) →
      ∀ x, (ms j).strand? src.concerns = some x → FrameReach.Given c env (ms j) x src)
    (start : HoldsTame (Machine.start c : Machine SourcePt)) : ∀ j, j ≤ t → HoldsTame (ms j) := by
  suffices all : ∀ j, j ≤ t → ∀ n, n ≤ j → HoldsTame (ms n) from fun j le => all j le j (Nat.le_refl j)
  intro j
  induction j with
  | zero =>
    intro _ n le
    obtain rfl := Nat.le_zero.mp le
    rw [run.1]
    exact start
  | succ j ih =>
    intro early n le
    have past := ih (Nat.le_of_succ_le early)
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact past n (Nat.le_of_lt_succ lt)
    obtain ⟨src, step⟩ := run.2 j early
    have before : RunTo c env ms j := ⟨run.1, fun i lt => run.2 i (Nat.lt_trans lt early)⟩
    have reach := run.started (Nat.le_of_succ_le early)
    have none_ := none_.before reach (run.reaches (Nat.le_of_succ_le early) (Nat.le_refl t))
    have at_ := DescribeProof.MemberStacks.located inputs.accepts inputs.formed inputs.texts inputs.once reach none_
    refine held_step (FrameReach.struct_reaches reach) step (given j early src step)
      (fun x look => at_.straight x (List.mem_of_find?_eq_some look)) (fun x f fs look idle mode frames => ?_)
      (past j (Nat.le_refl j))
    exact row_tame inputs reads rd fns before none_ past
      ⟨reach, LateSteps.goingBefore step, look, idle, mode, fs, frames⟩

/-- **No row before the first overlap names a member's private reference.** -/
theorem rowsClear (inputs : CalleeRows.Inputs c ty)
    (reads : StateReading c.code.base.source c.code.base.params sp bound) (rd : ReleasesNamed c.code.base.params)
    (fns : SourceNames.Fns c.code.base.source) (run : RunTo c env ms t) (none_ : NoneTaken (ms t))
    (old : ∀ j, j ≤ t → HoldsTame (ms j)) : RowsClear c env ms t := by
  intro q less s st fr store evs ctl active ran
  have before : RunTo c env ms q := ⟨run.1, fun i lt => run.2 i (Nat.lt_trans lt less)⟩
  have reach := active.1
  have none_ := none_.before reach (run.reaches (Nat.le_of_lt less) (Nat.le_refl t))
  have at_ := DescribeProof.MemberStacks.located inputs.accepts inputs.formed inputs.texts inputs.once reach none_
  have row := row_tame inputs reads rd fns before none_ (fun n le => old n (Nat.le_trans le (Nat.le_of_lt less)))
    active (Got := fun _ => True)
  obtain ⟨control, _, _, events⟩ := row.run (at_.straight st (List.mem_of_find?_eq_some active.2.2.1)) (final := evs)
    (fun p v _ _ _ here => old q (Nat.le_of_lt less) _ v here) (fun _ _ _ _ _ => trivial) .refl
    (fun _ _ _ get => get) ran
  refine ⟨fun a ha => ?_, fun d hd => (control.places d hd).clear⟩
  obtain ⟨e, he, is⟩ := List.mem_filterMap.mp ha
  have fine := (events e he).resolve_left List.not_mem_nil
  cases e with
  | access b v =>
    cases is
    exact fine.1.clear
  | refBind => cases is

#print axioms tameHeld
#print axioms rowsClear

end Kernel.CallProof.TamePlaces
