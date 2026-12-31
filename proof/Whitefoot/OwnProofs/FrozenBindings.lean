module

public import Whitefoot.OwnProofs.Anchors
public import Whitefoot.OwnProofs.FrozenLocations
public import Whitefoot.OwnProofs.KeySetEdges
public import Whitefoot.OwnProofs.SelectorIdentities
public import Whitefoot.OwnProofs.RowShares

/-!
# What a reference into a frozen value is formed from [SHARE-1, REF-1]

A written place that leads into a frozen value either starts in one, or
crosses a handle first. The handle is then the one the machine records for the
reference (`crossedHandle`), and the part of a resolved location up to its
first `content` step selects it (`crossed_location`). So a location of a
reference formed into a frozen value leads there through a handle the
reference depends on (`source_crosses`), which `FrozenAt` says of a reference
variable.
-/

@[expose] public section


namespace Kernel.FrozenBindings

open Joins RowOperands KeySets FrozenLocations RowBinding

section
variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
theorem beforeContent_more : ∀ {ss front : List (StepR Ty)} (more : List (StepR Ty)),
    beforeContent ss = some front → beforeContent (ss ++ more) = some front
  | [], _, _, h => by cases h
  | a :: ss, front, more, h => by
    by_cases hc : a = .content
    · subst hc
      exact h
    · have step (xs : List (StepR Ty)) : beforeContent (a :: xs) = (beforeContent xs).map (a :: ·) := by
        cases a <;> first | rfl | exact absurd rfl hc
      rw [List.cons_append, step]
      rw [step] at h
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [beforeContent_more more ht]
      rfl

omit [DecidableEq Ty] in
theorem content_of_before {ss : List (StepR Ty)} (h : beforeContent ss = none) : .content ∉ ss := by
  intro mem
  obtain ⟨n, here, first⟩ := first_content ss mem
  have cut : ss = ss.take n ++ .content :: ss.drop (n + 1) := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp here
    rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  rw [cut, beforeContent_at first] at h
  cases h

omit [DecidableEq Ty] in
theorem before_free : ∀ {ss front : List (StepR Ty)}, beforeContent ss = some front → .content ∉ front
  | [], _, h => by cases h
  | a :: ss, front, h => by
    by_cases hc : a = .content
    · subst hc
      cases h
      exact List.not_mem_nil
    · have step : beforeContent (a :: ss) = (beforeContent ss).map (a :: ·) := by
        cases a <;> first | rfl | exact absurd rfl hc
      rw [step] at h
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact fun m => (List.mem_cons.mp m).elim (fun e => hc e.symm) (before_free ht)

omit [DecidableEq Ty] in
/-- A location's handle is that of any place further along it. -/
theorem handlePart_extend {l k : Loc Ty} (ss : List (StepR Ty)) (h : l.handlePart = some k) :
    (l.extend ss).handlePart = some k := by
  cases l with
  | path p =>
    obtain ⟨front, cut, rfl⟩ := Option.map_eq_some_iff.mp (show (beforeContent p.steps).map _ = some k from h)
    show (beforeContent (p.steps ++ ss)).map _ = _
    rw [beforeContent_more ss cut]
    rfl
  | cover a t suf crossed =>
    simp only [Loc.extend, Loc.handlePart] at h ⊢
    cases cut : beforeContent a.steps with
    | some front =>
      rw [cut] at h
      exact h
    | none =>
      rw [cut] at h
      by_cases hc : crossed.content = true
      · simpa only [hc, ite_true] using h
      · simp only [hc] at h ⊢
        obtain ⟨front, cut', rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Bool.false_eq_true, ite_false, beforeContent_more ss cut', Option.map_some]

omit [DecidableEq Ty] in
theorem known_extend (l : Loc Ty) (ss : List (StepR Ty)) : (l.extend ss).known.root = l.known.root := by
  cases l <;> rfl

omit [DecidableEq Ty] in
theorem resolve_extend (a : AState Ty) (p : RPlace Ty) {ss : List (StepR Ty)} (nd : .deref ∉ ss) :
    resolve a (p.extend ss) = (resolve a p).map (·.extend ss) := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding r =>
    cases steps with
    | nil =>
      cases ss with
      | nil => rfl
      | cons s ss => cases s <;> first | rfl | exact absurd List.mem_cons_self nd
    | cons s steps =>
      cases s
      case deref =>
        simp only [resolve, RPlace.extend, List.cons_append]
        cases a.holders.find? (·.name == r) with
        | none => rfl
        | some h =>
          simp only [List.map_map]
          refine List.map_congr_left fun l _ => ?_
          cases l <;> simp [Loc.extend, RPlace.extend, List.append_assoc]
      all_goals rfl
  | _ => rfl

omit [DecidableEq Ty] in
theorem placed_of {steps : List (StepR Ty)} (nd : .deref ∉ steps) (parts : PartFree steps) :
    steps.all StepR.placed = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  cases x with
  | deref => exact absurd hx nd
  | part t w => exact absurd hx (parts t w)
  | _ => rfl

variable {tc : TypeCells Ty} {val : Valuation} {s : Store} {act : ActId} {rt rt' : Root → Option Ty} {G : TargetMap}

/-- A location holds what further steps select from what it holds. -/
theorem holds_extend {l : Loc Ty} {x y : Sel} {ss : List (StepR Ty)} (resolved : Joins.Resolved l)
    (holds : locHolds tc val s act l x.places x.base? = true) (nd : .deref ∉ ss)
    (steps : stepsFrom tc val s x ss = some y) : locHolds tc val s act (l.extend ss) y.places y.base? = true := by
  cases l with
  | path p => exact (RowComparison.Selected.extend (G := fun _ => none) ⟨resolved, holds, trivial⟩ nd steps).holds
  | cover a t suf crossed =>
    obtain ⟨chosen, bounds⟩ := Bool.and_eq_true_iff.mp holds
    exact Bool.and_eq_true_iff.mpr
      ⟨cover_iff.mpr (RowComparison.encloses_steps nd steps (cover_iff.mp chosen)), bounds⟩

/-- A location that selects a handle outside every frozen value is, past the
handle, the location of what it leads to, and its part up to the handle
selects the handle. -/
theorem handle_key {l : Loc Ty} {q : Place} {rest : List (StepR Ty)}
    (w : TypedLocation tc val s rt act G l (.one q)) (nf : q.root.isFrozen = false)
    (parts : PartFree l.known.steps) (partsBelow : SuffixPartFree l)
    (plain : ∀ b id ss cr, l = .cover b id ss cr → machineName id.2 = false)
    (typed : (RowEdit.addressTy tc s rt q).any tc.selects = true) :
    ∃ k, (l.extend (.content :: rest)).handlePart = some k ∧ Reads tc val s rt act G q k := by
  have holds : locHolds tc val s act l [q] none = true := w.selection.holds
  have resolved : .deref ∉ l.known.steps := fun h => w.selection.resolved _ h rfl
  have placed := placed_of resolved parts
  have outer := encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at outer
  have free : .content ∉ l.known.steps :=
    Joins.no_content (fun x hx => w.selection.resolved x hx) outer (.inl (List.mem_singleton_self q)) nf
  cases l with
  | path p =>
    refine ⟨.path p, ?_, placed, (fun _ _ _ _ eq => nomatch eq), holds, w.known, rfl, typed⟩
    have free : .content ∉ p.steps := free
    show (beforeContent (p.steps ++ .content :: rest)).map _ = _
    rw [beforeContent_at free]
    rfl
  | cover b id ss cr =>
    have bare : beforeContent b.steps = none := beforeContent_none free
    by_cases hc : cr.content = true
    · have name : machineName ("$handle" ++ id.2) = true := by
        have h : ("$handle" ++ id.2).startsWith "$" = true := by
          rw [String.startsWith_string_iff, String.toList_append]
          exact ⟨['h', 'a', 'n', 'd', 'l', 'e'] ++ id.2.toList, rfl⟩
        unfold machineName
        exact Bool.or_eq_true_iff.mpr (Or.inl h)
      refine ⟨.cover b (id.1, "$handle" ++ id.2) [] {}, ?_, placed, ?_, holds, w.known, own_below name, typed⟩
      · simp only [Loc.extend, Loc.handlePart, bare, hc, ite_true]
      · rintro _ _ _ _ eq
        cases eq
        rfl
    · obtain ⟨start, map, wf, walk, run, capture⟩ := w.selection.mapped
      have one : walk = .one q := by
        cases walk with
        | one z =>
          have eq : [q] = [z] := by simpa [Sel.matchesCapture, Sel.places] using (Bool.and_eq_true_iff.mp capture).1
          rw [(List.cons.inj eq).1]
        | elems => simp [Sel.matchesCapture, Sel.base?] at capture
      have raw : ss.foldl (ovStep tc val s) (some start) = some (.one q) := by
        rw [← one]
        exact formation_raw ss (some start) run
      have reached : Encloses (ss.foldl (ovStep tc val s) (some start)) [q] none := by
        rw [raw]
        exact (RowComparison.encloses_self (st := s) (.one q)).outside
      have inner : .content ∉ ss := Joins.no_content (tc := tc) (v := val) (st := s) (o := some start)
        (ts := [q]) (base := none) (fun x hx eq => w.resolved (eq ▸ hx)) reached (.inl (List.mem_singleton_self q)) nf
      have suffix := placed_of w.resolved partsBelow
      refine ⟨.cover b id ss cr, ?_, placed, ?_, holds, w.known, ?_, typed⟩
      · simp only [Loc.extend, Loc.handlePart, bare, hc, Bool.false_eq_true, ite_false, beforeContent_at inner,
          Option.map_some]
      · rintro _ _ _ _ eq
        cases eq
        exact suffix
      · have mapped : G.atKey q id = some start := (atKey_other (plain b id ss cr rfl)).trans map
        have capture' : walk.matchesCapture ss [q] none = true := capture
        have below : basesTyped tc val s rt (G id) ss = true := w.suffix
        rw [map] at below
        simp [Loc.typedBelow, Loc.readsBelow, mapped, wf, run, Held.targets, Held.base, capture', below]

end

section
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {val : Valuation} {entry s : Store} {act : ActId}
  {rt rt' : Root → Option Ty} {G : TargetMap} {a : AState Ty} {refs : List (String × Option Sel)} {sel : Sel}

omit [DecidableEq Ty] in
/-- Where a place starts in the store of its formation is where it starts in
the current one: a parameter's target is the same. -/
theorem start_formed {p : RPlace Ty}
    (saved : ∀ name, p.root = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name)) :
    startSel c (formationStore entry s act p.root) act refs p = startSel c s act refs p := by
  rcases p with ⟨root, steps⟩
  cases root with
  | refParam name =>
    show rootSel (s.setRoot (.binding act (entryName name)) (entry.root? (.binding act (entryName name)))) act
      (.refParam name) = rootSel s act (.refParam name)
    rw [← saved name rfl]
    simp only [rootSel, Store.root?_setRoot_self]
  | _ => rfl

/-- What a fresh resolution past a handle resolves its part up to the handle
to. -/
theorem cut_fresh {r : SRoot} {front rest : List (StepR Ty)}
    (nd : .deref ∉ (writtenSteps c ⟨r, front ++ .content :: rest⟩).2)
    (saved : ∀ name, r = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name))
    (fresh : RowEdit.fresh c val entry s rt' act refs ⟨r, front ++ .content :: rest⟩ = some sel) :
    .deref ∉ (.content :: rest : List (StepR Ty)) ∧
    holderOf c ⟨r, front ++ .content :: rest⟩ = holderOf c ⟨r, front⟩ ∧
    (writtenSteps c ⟨r, front ++ .content :: rest⟩).2 = (writtenSteps c ⟨r, front⟩).2 ++ .content :: rest ∧
    ∃ q o, RowEdit.fresh c val entry s rt' act refs ⟨r, front⟩ = some (.one q) ∧
      resolvePlaceWith (selStep c.tc val s) c.body s act refs ⟨r, front⟩ = some (.one q) ∧
      s.get? q = some (.owned (.handle o)) ∧
      ((RowEdit.addressTy c.tc s rt' q).any fun t => c.tc.handle t && (stepTy c.tc t (.content : StepR Ty)).isSome) = true ∧
      stepsFrom c.tc val s (.one q) (.content :: rest) = some sel ∧
      stepsFrom c.tc val s (.one ⟨.frozen o, []⟩) rest = some sel := by
  obtain ⟨tail, holder, steps⟩ := cut_steps nd
  refine ⟨tail, holder, steps, ?_⟩
  have start : startSel c (formationStore entry s act r) act refs ⟨r, front ++ .content :: rest⟩ =
      startSel c (formationStore entry s act r) act refs ⟨r, front⟩ := by
    unfold startSel
    rw [holder]
  unfold RowEdit.fresh at fresh
  rw [resolve_split, steps, List.foldl_append, start] at fresh
  cases mid : (writtenSteps c ⟨r, front⟩).2.foldl
      (fun (acc : Option Sel) a => acc.bind fun sel => RowEdit.freshStep c.tc val s rt' sel a)
      (startSel c (formationStore entry s act r) act refs ⟨r, front⟩) with
  | none =>
    rw [mid, RowEdit.freshFold_none] at fresh
    cases fresh
  | some m =>
    rw [mid] at fresh
    have fresh0 : RowEdit.fresh c val entry s rt' act refs ⟨r, front⟩ = some m := by
      unfold RowEdit.fresh
      rw [resolve_split]
      exact mid
    have raw : resolvePlaceWith (selStep c.tc val s) c.body s act refs ⟨r, front⟩ = some m := by
      rw [resolve_split, ← start_formed (entry := entry) (p := ⟨r, front⟩) saved]
      exact formation_raw _ _ (RowEdit.fresh_fold _ _ mid)
    have formed := RowEdit.fresh_fold _ _ fresh
    rw [List.foldl_cons, Option.bind_some] at fresh
    cases hc : RowEdit.freshStep c.tc val s rt' m .content with
    | none =>
      rw [hc, RowEdit.freshFold_none] at fresh
      cases fresh
    | some m1 =>
      rw [hc] at fresh
      unfold RowEdit.freshStep at hc
      split at hc
      case isFalse => cases hc
      rename_i fits
      cases m with
      | elems => simp [RowEdit.parentFits] at fits
      | one q =>
        obtain ⟨slot, value⟩ := Bool.and_eq_true_iff.mp
          (show (((RowEdit.addressTy c.tc s rt' q).any fun t =>
              c.tc.handle t && (stepTy c.tc t (.content : StepR Ty)).isSome) &&
            match s.get? q with
            | some (.owned (.handle _)) => true
            | _ => false) = true from fits)
        split at value
        case h_2 => cases value
        rename_i o get
        have next := formation_sel hc
        simp only [selStep, get, Option.some.injEq] at next
        subst next
        exact ⟨q, o, fresh0, raw, get, slot, formed, RowEdit.fresh_fold _ _ fresh⟩

omit [DecidableEq Ty] in
theorem content_selects {tc : TypeCells Ty} {t : Ty} (handle : tc.handle t = true)
    (enters : (stepTy tc t (.content : StepR Ty)).isSome = true) : tc.selects t = true := by
  unfold TypeCells.selects
  simp only [stepTy, TypeCells.frozenType] at enters
  split at enters
  · rename_i eq
    simp [handle, eq]
  · cases enters

/-- What lies under the whole of a frozen value a place's handle names, or is
reached from there, is reached from the place. -/
theorem enters_from {st : Store} {q : Place} {o : ObjId} (get : st.get? q = some (.owned (.handle o))) {w : Place}
    (h : Covered st (some (.one ⟨.frozen o, []⟩)) w) : q.enters st w = true := by
  have base : EnteredFrom st q ⟨.frozen o, []⟩ := ⟨[], o, rfl, .last ⟨_, get, by simp [Owned.handles]⟩⟩
  refine entered_iff.mpr ?_
  rcases h with under | ⟨r, hr, inner⟩
  · obtain ⟨r, hr, cover⟩ := under.reach
    rw [ov_reach_one.mp hr] at cover
    exact base.under cover
  · rw [ov_reach_one.mp hr] at inner
    exact base.trans inner

/-- The handle a checked place crosses names a frozen object and has the type
of a handle that enters its value. -/
theorem crossed_typed {p : RPlace Ty} (nd : .deref ∉ (writtenSteps c p).2)
    (saved : ∀ name, p.root = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name))
    (fresh : RowEdit.fresh c val entry s rt' act refs p = some sel) {q : Place}
    (cross : q ∈ crossedHandle c.tc c.body val s s act refs p) :
    q.root.isFrozen = false ∧ (∃ o, s.get? q = some (.owned (.handle o))) ∧
      ∃ t, RowEdit.addressTy c.tc s rt' q = some t ∧ c.tc.selects t = true := by
  rcases p with ⟨r, steps⟩
  unfold crossedHandle at cross
  cases cut : beforeContent steps with
  | none => simp [cut] at cross
  | some front =>
    obtain ⟨rest, rfl⟩ := beforeContent_split cut
    obtain ⟨_, _, _, q', o, _, raw, get, slot, _⟩ := cut_fresh nd saved fresh
    simp only [cut, Option.bind_some, raw] at cross
    split at cross
    · cases cross
    rename_i nf
    obtain rfl := List.mem_singleton.mp cross
    refine ⟨Bool.eq_false_iff.mpr nf, ⟨o, get⟩, ?_⟩
    cases typed : RowEdit.addressTy c.tc s rt' q with
    | none => simp [typed] at slot
    | some t =>
      rw [typed] at slot
      obtain ⟨handle, enters⟩ := Bool.and_eq_true_iff.mp slot
      exact ⟨t, rfl, content_selects handle enters⟩

omit [DecidableEq Ty] in
/-- The handle a resolved place crosses is held where the place resolves. -/
theorem crossed_backed {p : RPlace Ty} {sel : Sel} (nd : .deref ∉ (writtenSteps c p).2)
    (raw : resolvePlaceWith (selStep c.tc val s) c.body s act [] p = some sel) {q : Place}
    (cross : q ∈ crossedHandle c.tc c.body val s s act [] p) : selectorBacked (s.get? q) = true := by
  rcases p with ⟨r, steps⟩
  unfold crossedHandle at cross
  cases cut : beforeContent steps with
  | none => simp [cut] at cross
  | some front =>
    obtain ⟨rest, rfl⟩ := beforeContent_split cut
    obtain ⟨_, holder, written⟩ := cut_steps nd
    have same : startSel c s act [] ⟨r, front⟩ = startSel c s act [] ⟨r, front ++ .content :: rest⟩ := by
      unfold startSel
      rw [holder]
    simp only [cut, Option.bind_some] at cross
    cases found : resolvePlaceWith (selStep c.tc val s) c.body s act [] ⟨r, front⟩ with
    | none => simp [found] at cross
    | some m =>
      cases m with
      | elems => simp [found] at cross
      | one q' =>
        have whole := found
        rw [resolve_split] at whole
        rw [resolve_split, written, List.foldl_append, List.foldl_cons, ← same, whole, Option.bind_some] at raw
        simp only [found] at cross
        split at cross
        · cases cross
        obtain rfl := List.mem_singleton.mp cross
        cases next : selStep c.tc val s (.one q) (.content : StepR Ty) with
        | none =>
          rw [next, foldl_none] at raw
          cases raw
        | some y =>
          simp only [selStep] at next
          split at next
          · rename_i get
            rw [get]
            rfl
          · cases next

omit [DecidableEq Ty] in
theorem written_mem {p : RPlace Ty} {x : StepR Ty} (h : x ∈ (writtenSteps c p).2) : x ∈ p.steps := by
  unfold writtenSteps at h
  split at h
  · rename_i eq
    rw [eq]
    exact List.mem_cons_of_mem _ h
  · exact h

/-- Each handle a formation crosses lies in a frozen value or is the one the
reference records. -/
theorem crossings {p : RPlace Ty} {R : Root} {x z mid : Sel} (nd : .deref ∉ (writtenSteps c p).2)
    (start : startSel c s act [] p = some x) (below : under R x)
    (formed : (writtenSteps c p).2.foldl
      (fun (acc : Option Sel) a => acc.bind fun sel => formationStep c.tc val s sel a) (some x) = some z)
    {n : Nat} (here : (writtenSteps c p).2[n]? = some .content)
    (reach : ((writtenSteps c p).2.take n).foldl
      (fun (acc : Option Sel) a => acc.bind fun sel => formationStep c.tc val s sel a) (some x) = some mid) :
    (anchor mid).root.isFrozen = true ∨ anchor mid ∈ crossedHandle c.tc c.body val s s act [] p := by
  by_cases first : .content ∈ (writtenSteps c p).2.take n
  · rcases fold_inside _ x mid below (fun m => nd (List.mem_of_mem_take m)) reach with ⟨no, _⟩ | ⟨_, o, frozen⟩
    · exact absurd first no
    · left
      rw [under_anchor frozen]
      rfl
  rcases p with ⟨r, steps⟩
  cases cut : beforeContent steps with
  | none => exact absurd (written_mem (List.mem_of_getElem? here)) (content_of_before cut)
  | some front =>
    obtain ⟨rest, rfl⟩ := beforeContent_split cut
    obtain ⟨_, holder, written⟩ := cut_steps nd
    have free : .content ∉ (writtenSteps c ⟨r, front⟩).2 := fun m => before_free cut (written_mem m)
    have len : n = (writtenSteps c ⟨r, front⟩).2.length := by
      rcases Nat.lt_trichotomy n (writtenSteps c ⟨r, front⟩).2.length with lt | eq | gt
      · rw [written, List.getElem?_append_left lt] at here
        exact absurd (List.mem_of_getElem? here) free
      · exact eq
      · refine absurd (List.mem_iff_getElem?.mpr ⟨(writtenSteps c ⟨r, front⟩).2.length, ?_⟩) first
        rw [List.getElem?_take_of_lt gt, written, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
    subst len
    rw [written, List.take_left' rfl] at reach
    have same : startSel c s act [] ⟨r, front⟩ = some x := by
      rw [← start]
      unfold startSel
      rw [holder]
    have raw : resolvePlaceWith (selStep c.tc val s) c.body s act [] ⟨r, front⟩ = some mid := by
      rw [resolve_split, same]
      exact formation_raw _ _ reach
    rw [written, List.foldl_append, List.foldl_cons, reach, Option.bind_some] at formed
    cases next : formationStep c.tc val s mid .content with
    | none =>
      rw [next, foldl_none (formationStep c.tc val s)] at formed
      cases formed
    | some y =>
      have entered := formation_sel next
      cases mid with
      | elems b es => simp [selStep] at entered
      | one q =>
        show q.root.isFrozen = true ∨ q ∈ _
        cases nf : q.root.isFrozen with
        | true => exact .inl rfl
        | false =>
          refine .inr ?_
          unfold crossedHandle
          simp [cut, raw, nf]

/-- The handle a written place crosses is selected by the part of one of its
locations that leads to it, and the places the location selects lie in the
values the handle leads to. -/
theorem crossed_location {p : RPlace Ty}
    (good : Joins.Good (fun _ => True) a) (shared : targetsShared c.tc val s rt c.body act G a = true)
    (wf : rangesWellFormed s = true) (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r)
    (ready : FirstEvent.Ready c a p) (nd : .deref ∉ (writtenSteps c p).2)
    (saved : ∀ name, p.root = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name))
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry s rt' act refs p = some sel)
    (paths : Joins.Paths (fun _ => True) (resolve a p))
    (plain : ∀ l ∈ resolve a p, ∀ b id ss cr, l = .cover b id ss cr → machineName id.2 = false)
    {q : Place} (cross : q ∈ crossedHandle c.tc c.body val s s act refs p) :
    ∃ l ∈ resolve a p, ∃ k, l.handlePart = some k ∧ Reads c.tc val s rt act G q k ∧
      (RowEdit.addressTy c.tc s rt q).any c.tc.handle = true ∧
      locHolds c.tc val s act l sel.places sel.base? = true ∧
      ∀ w, w ∈ sel.places ∨ sel.base?.map RunBase.toPlace = some w → q.enters s w = true := by
  rcases p with ⟨r, steps⟩
  unfold crossedHandle at cross
  cases cut : beforeContent steps with
  | none => simp [cut] at cross
  | some front =>
    obtain ⟨rest, rfl⟩ := beforeContent_split cut
    obtain ⟨tail, holder, written, q', o, fresh0, raw, get, slot, whole, inner⟩ := cut_fresh nd saved fresh
    simp only [cut, Option.bind_some, raw] at cross
    split at cross
    · cases cross
    rename_i nf
    obtain rfl := List.mem_singleton.mp cross
    have nf : q.root.isFrozen = false := Bool.eq_false_iff.mpr nf
    have ready0 : FirstEvent.Ready c a ⟨r, front⟩ := by
      refine ⟨fun x hx => ready.1 x (holder.trans hx), fun x hx => ready.2 x ?_⟩
      exact (FirstEvent.owner_extend c ⟨r, front⟩ _ tail).trans hx
    have nd0 : .deref ∉ (writtenSteps c ⟨r, front⟩).2 := fun m => nd (by rw [written]; exact List.mem_append_left _ m)
    obtain ⟨l, hl, w⟩ := source_location good shared wf agree ready0 nd0 saved lookup fresh0 nf
    have mem : l.extend (.content :: rest) ∈ resolve a ⟨r, front ++ .content :: rest⟩ := by
      rw [show (⟨r, front ++ .content :: rest⟩ : RPlace Ty) = (⟨r, front⟩ : RPlace Ty).extend (.content :: rest) from rfl,
        resolve_extend a _ tail]
      exact List.mem_map_of_mem hl
    have paths := paths _ mem
    have parts : PartFree l.known.steps := fun t w m => paths.knownParts t w (by
      cases l with
      | path => exact List.mem_append_left _ m
      | cover => exact m)
    have partsBelow : SuffixPartFree l := by
      cases l with
      | path => trivial
      | cover b id ss cr =>
        intro t w m
        exact (show PartFree (ss ++ .content :: rest) from paths.suffixParts) t w (List.mem_append_left _ m)
    have slot : ((RowEdit.addressTy c.tc s rt q).any fun t =>
        c.tc.handle t && (stepTy c.tc t (.content : StepR Ty)).isSome) = true := by
      rw [← RowEdit.address_root (agree _ nf)]
      exact slot
    obtain ⟨t, typed, handle, enters⟩ : ∃ t, RowEdit.addressTy c.tc s rt q = some t ∧ c.tc.handle t = true ∧
        (stepTy c.tc t (.content : StepR Ty)).isSome = true := by
      cases typed : RowEdit.addressTy c.tc s rt q with
      | none => simp [typed] at slot
      | some t =>
        rw [typed] at slot
        exact ⟨t, rfl, Bool.and_eq_true_iff.mp slot⟩
    obtain ⟨k, hk, reads⟩ := handle_key (rest := rest) w nf parts partsBelow
      (fun b id ss cr eq => plain _ mem b id (ss ++ .content :: rest) cr (by rw [eq]; rfl))
      (by rw [typed]; exact content_selects handle enters)
    have enc := RowComparison.encloses_steps (fun m => tail (List.mem_cons_of_mem _ m)) inner
      (RowComparison.encloses_self (st := s) (.one ⟨.frozen o, []⟩))
    refine ⟨_, mem, k, hk, reads, by rw [typed]; exact handle,
      holds_extend w.selection.resolved w.selection.holds tail whole, fun w hw => ?_⟩
    rcases hw with hw | hw
    · exact enters_from get (enc.1 w hw)
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
      rcases enc.2 b hb with cover | ⟨es, eq⟩
      · exact enters_from get cover
      · cases eq

omit [DecidableEq Ty] in
theorem under_of_sibs {x : Sel} (sibs : SibsO (some x)) : under x.storage.root x := by
  cases x with
  | one => rfl
  | elems b es => exact ⟨rfl, fun e he => by obtain ⟨k, rfl⟩ := sibs e he; rfl⟩

omit [DecidableEq Ty] in
/-- Steps outside every frozen value from a selection outside them. -/
theorem steps_outside {tc : TypeCells Ty} {ss : List (StepR Ty)} {x y : Sel} (sibs : SibsO (some x))
    (nf : x.inFrozen = false) (nd : .deref ∉ ss) (free : .content ∉ ss) (steps : stepsFrom tc val s x ss = some y) :
    y.inFrozen = false := by
  have inner := fold_under ss x y (under_of_sibs sibs) nd free steps
  have root : y.storage.root = x.storage.root := by
    cases y with
    | one => exact inner
    | elems => exact inner.1
  unfold Sel.inFrozen
  rw [root]
  exact nf

omit [DecidableEq Ty] in
/-- A handle that leads to each place of a live reference in a frozen value
leads to what those places lead to: the reference's record names a handle for
each place its selection covers there or reaches through further handles. -/
theorem anchored_reaches {held : Held} {z : Sel} {r : Root} (wf : rangesWellFormed s = true)
    (anchored : held.anchored s = true) (hz : held.sel? = some z) (stored : s.root? r = some held)
    (frozen : z.inFrozen = true) {w : Place}
    (below : Covered s (some z) w ∨ z.base?.map RunBase.toPlace = some w) :
    ∃ q ∈ held.selectors, q.root.isFrozen = false ∧ (∃ o, s.get? q = some (.owned (.handle o))) ∧
      EnteredFrom s q w := by
  have anchored := Anchors.anchored_iff.mp anchored
  have eq : held = z.capture held.selectors := by
    cases held <;> simp [Held.sel?] at hz <;> subst hz <;> rfl
  have sibs := stored_sibs wf (by rw [← eq]; exact stored)
  have places : ∀ q ∈ z.places, q ∈ held.named := by
    intro q hq
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    cases held <;> simp [Held.sel?] at hz <;> subst hz <;> exact hq
  have baseOf : ∀ b es, z = .elems b es → b.toPlace ∈ held.named := by
    intro b es e
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    subst e
    cases held <;> simp [Held.sel?] at hz
    rw [hz.1]
    exact List.mem_singleton_self _
  have start : ∀ q, q ∈ held.named → q.root.isFrozen = true → ∀ v, (q.covers v = true ∨ EnteredFrom s q v) →
      ∃ q' ∈ held.selectors, q'.root.isFrozen = false ∧ (∃ o, s.get? q' = some (.owned (.handle o))) ∧
        EnteredFrom s q' v := by
    intro q hq inner v on
    obtain ⟨q', mem, nf, handle, enters⟩ := anchored q hq inner
    exact ⟨q', mem, nf, handle, on.elim (fun c => enters.under c) (fun e => enters.trans e)⟩
  have reach : ∀ r ∈ ovReach (some z), ∀ v, (r.covers v = true ∨ EnteredFrom s r v) →
      ∃ q' ∈ held.selectors, q'.root.isFrozen = false ∧ (∃ o, s.get? q' = some (.owned (.handle o))) ∧
        EnteredFrom s q' v := by
    intro r hr v on
    cases z with
    | one x =>
      rw [ov_reach_one.mp hr] at on
      exact start x (places x (List.mem_singleton_self x)) frozen v on
    | elems b es =>
      rcases ov_reach_elems.mp hr with mem | ⟨_, rfl⟩
      · exact start r (places r mem) ((ov_place_frozen sibs mem).trans frozen) v on
      · refine start b.toPlace (baseOf b es rfl) frozen v ?_
        exact on.imp (fun c => ov_covers_trans (ov_covers_below b.toPlace [Layout.lengths]) c)
          (fun h => h.above (ov_covers_below b.toPlace [Layout.lengths]))
  rcases below with (under | ⟨r, hr, inner⟩) | base
  · obtain ⟨r, hr, le⟩ := under.reach
    exact reach r hr w (.inl le)
  · exact reach r hr w (.inr inner)
  · cases z with
    | one => cases base
    | elems b es =>
      obtain rfl : b.toPlace = w := Option.some.inj base
      exact start b.toPlace (baseOf b es rfl) frozen _ (.inl (ov_covers_refl _))

/-- What a formed place selects in a frozen value is reached from the handle
the place crosses, or lies in or below a frozen value its start selects. -/
theorem formed_reached {p : RPlace Ty} (nd : .deref ∉ (writtenSteps c p).2)
    (sibs : ∀ z, startSel c s act refs p = some z → SibsO (some z))
    (formed : resolvePlaceWith (formationStep c.tc val s) c.body s act refs p = some sel) {w : Place}
    (hw : w ∈ sel.places ∨ sel.base?.map RunBase.toPlace = some w) (inside : w.root.isFrozen = true) :
    (∃ q ∈ crossedHandle c.tc c.body val s s act refs p, q.root.isFrozen = false ∧
        (∃ o, s.get? q = some (.owned (.handle o))) ∧ EnteredFrom s q w) ∨
      ∃ z, startSel c s act refs p = some z ∧ z.inFrozen = true ∧
        (Covered s (some z) w ∨ z.base?.map RunBase.toPlace = some w) := by
  rw [resolve_split] at formed
  cases start : startSel c s act refs p with
  | none =>
    rw [start, foldl_none] at formed
    cases formed
  | some z =>
  rw [start] at formed
  have walk : stepsFrom c.tc val s z (writtenSteps c p).2 = some sel := formed
  cases nf : z.inFrozen with
  | true =>
    refine .inr ⟨z, rfl, nf, ?_⟩
    have enc := RowComparison.encloses_steps nd walk (RowComparison.encloses_self (st := s) z)
    rcases hw with hw | hw
    · exact .inl (enc.1 w hw)
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
      rcases enc.2 b hb with cover | ⟨es, eq⟩
      · exact .inl cover
      · cases eq
        exact .inr rfl
  | false =>
    refine .inl ?_
    rcases p with ⟨r, steps⟩
    have free {ss : List (StepR Ty)} (no : .content ∉ ss) : .content ∉ (writtenSteps c ⟨r, ss⟩).2 := by
      intro m
      refine no ?_
      unfold writtenSteps at m
      split at m
      · rename_i eq
        rw [show ss = _ from eq]
        exact List.mem_cons_of_mem _ m
      · exact m
    cases cut : beforeContent steps with
    | none =>
      have inner := fold_under _ z sel (under_of_sibs (sibs z start)) nd (free (content_of_before cut)) walk
      have root : w.root = z.storage.root := by
        rcases hw with hw | hw
        · cases sel with
          | one q => rw [List.mem_singleton.mp hw]; exact inner
          | elems b es => exact inner.2 w hw
        · cases sel with
          | one q => cases hw
          | elems b es =>
            obtain rfl : b.toPlace = w := Option.some.inj hw
            exact inner.1
      rw [root] at inside
      rw [show z.inFrozen = z.storage.root.isFrozen from rfl, inside] at nf
      cases nf
    | some front =>
      obtain ⟨rest, rfl⟩ := beforeContent_split cut
      obtain ⟨tail, holder, written⟩ := cut_steps nd
      have start0 : startSel c s act refs ⟨r, front⟩ = some z := by
        rw [← start]
        unfold startSel
        rw [holder]
      have nd0 : .deref ∉ (writtenSteps c ⟨r, front⟩).2 := fun m =>
        nd (by rw [written]; exact List.mem_append_left _ m)
      rw [written, List.foldl_append, List.foldl_cons] at formed
      cases mid : (writtenSteps c ⟨r, front⟩).2.foldl
          (fun (acc : Option Sel) a => acc.bind fun sel => formationStep c.tc val s sel a) (some z) with
      | none =>
        rw [mid, Option.bind_none, foldl_none] at formed
        cases formed
      | some m =>
        rw [mid, Option.bind_some] at formed
        cases next : formationStep c.tc val s m .content with
        | none =>
          rw [next, foldl_none] at formed
          cases formed
        | some y =>
          rw [next] at formed
          have step := formation_sel next
          rcases ov_content_shape (tc := c.tc) (val := val) (st := s) m with bad | ⟨q, o, rfl, get, enter⟩
          · rw [bad] at step
            cases step
          rw [enter] at step
          obtain rfl := Option.some.inj step
          have out : (Sel.one q).inFrozen = false :=
            steps_outside (sibs z start) nf nd0 (free (before_free cut)) mid
          have out : q.root.isFrozen = false := out
          have raw : resolvePlaceWith (selStep c.tc val s) c.body s act refs ⟨r, front⟩ = some (.one q) := by
            rw [resolve_split, start0]
            exact formation_raw _ _ mid
          refine ⟨q, by simp [crossedHandle, cut, raw, out], out, ⟨o, get⟩, ?_⟩
          have enc := RowComparison.encloses_steps (fun m => tail (List.mem_cons_of_mem _ m)) formed
            (RowComparison.encloses_self (st := s) (.one ⟨.frozen o, []⟩))
          rcases hw with hw | hw
          · exact entered_iff.mp (enters_from get (enc.1 w hw))
          · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
            rcases enc.2 b hb with cover | ⟨es, eq⟩
            · exact entered_iff.mp (enters_from get cover)
            · cases eq

/-- `held` is the reference a written place starts from: the one its reference
variable holds, or the one its parameter was passed. -/
def StartsAt (c : Ctx Ty) (s : Store) (act : ActId) (p : RPlace Ty) (held : Held) : Prop :=
  (∃ r, holderOf c p = some r ∧ s.root? (.binding act r) = some held) ∨
    ∃ n, p.root = .refParam n ∧ s.root? (.binding act (entryName n)) = some held

omit [DecidableEq Ty] in
/-- The records a place inherits are those of the reference it starts from. -/
theorem inherited_start {p : RPlace Ty} (nd : .deref ∉ (writtenSteps c p).2) {q : Place}
    (hq : q ∈ pathSelectors s act (fun _ => none) p) :
    ∃ held, StartsAt c s act p held ∧ q ∈ held.selectors := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding r =>
    cases steps with
    | nil => cases hq
    | cons a rest =>
      cases a with
      | deref =>
        have hh : holderOf c ⟨.binding r, .deref :: rest⟩ = some r := by
          cases hr : c.body.isRef r with
          | true => simp [holderOf, hr]
          | false => exact (nd (by simp [writtenSteps, holderOf, hr])).elim
        change q ∈ ((s.root? (.binding act r)).map Held.selectors).getD [] at hq
        cases stored : s.root? (.binding act r) with
        | none => rw [stored] at hq; cases hq
        | some held =>
          rw [stored] at hq
          exact ⟨held, .inl ⟨r, hh, stored⟩, hq⟩
      | _ => cases hq
  | refParam n =>
    have hq : q ∈ ((s.root? (.binding act (entryName n))).map Held.selectors).getD [] := by
      cases steps <;> exact hq
    cases stored : s.root? (.binding act (entryName n)) with
    | none => rw [stored] at hq; cases hq
    | some held =>
      rw [stored] at hq
      exact ⟨held, .inr ⟨n, rfl, stored⟩, hq⟩
  | _ => cases steps <;> cases hq

omit [DecidableEq Ty] in
/-- And the place inherits all of them. -/
theorem start_inherited {p : RPlace Ty} {held : Held} (start : StartsAt c s act p held) {q : Place}
    (hq : q ∈ held.selectors) : q ∈ pathSelectors s act (fun _ => none) p := by
  rcases start with ⟨r, hr, stored⟩ | ⟨n, root, stored⟩
  · obtain ⟨steps, rfl, _⟩ := holder_shape hr
    change q ∈ ((s.root? (.binding act r)).map Held.selectors).getD []
    rw [stored]
    exact hq
  · rcases p with ⟨_, steps⟩
    subst root
    have goal : q ∈ ((s.root? (.binding act (entryName n))).map Held.selectors).getD [] := by
      rw [stored]
      exact hq
    cases steps <;> exact goal

omit [DecidableEq Ty] in
/-- A start in a frozen value is that of a reference. -/
theorem frozen_starts {p : RPlace Ty} {z : Sel} (start : startSel c s act [] p = some z) (frozen : z.inFrozen = true) :
    ∃ held, StartsAt c s act p held ∧ held.sel? = some z ∧ ∃ r, s.root? r = some held := by
  unfold startSel at start
  cases hh : holderOf c p with
  | some r =>
    rw [hh] at start
    change (s.root? (.binding act r)).bind Held.sel? = some z at start
    obtain ⟨held, stored, sel⟩ := Option.bind_eq_some_iff.mp start
    exact ⟨held, .inl ⟨r, hh, stored⟩, sel, _, stored⟩
  | none =>
    rw [hh] at start
    change rootSel s act p.root = some z at start
    cases hr : p.root with
    | refParam n =>
      rw [hr] at start
      cases stored : s.root? (.binding act (entryName n)) with
      | none => simp [rootSel, stored] at start
      | some held =>
        refine ⟨held, .inr ⟨n, hr, stored⟩, ?_, _, stored⟩
        cases held <;> simp [rootSel, stored, Held.sel?] at start ⊢ <;> exact start
    | binding n =>
      rw [hr] at start
      cases (show some (Sel.one (Place.binding act n)) = some z from start)
      cases frozen
    | constant n =>
      rw [hr] at start
      cases (show some (Sel.one ⟨.constant n, []⟩) = some z from start)
      cases frozen
    | state n =>
      rw [hr] at start
      simp only [rootSel] at start
      split at start
      · cases start
        cases frozen
      · cases start

/-- A reference formed in the store records a handle for each place of a
frozen value it names, where the reference it starts from does. -/
theorem formed_anchored {p : RPlace Ty} {v : Held} (wf : rangesWellFormed s = true)
    (nd : .deref ∉ (writtenSteps c p).2)
    (formed : resolvePlaceWith (formationStep c.tc val s) c.body s act [] p = some sel) (hs : v.sel? = some sel)
    (keys : v.selectors = formedSelectors c.tc c.body val s act p)
    (known : ∀ held, StartsAt c s act p held → held.anchored s = true) : v.anchored s = true := by
  have sibs : ∀ z, startSel c s act [] p = some z → SibsO (some z) := by
    intro z start
    refine start_sibs (entry := s) (act := act) (refs := []) (c := c) (p := p) wf ?_ (fun _ _ => rfl) (fun _ _ _ => .inl rfl) ?_
    · intro name hh
      unfold startSel at start
      rw [hh] at start
      exact ⟨z, start⟩
    · rw [start_formed (entry := s) (p := p) (fun _ _ => rfl)]
      exact start
  refine Anchors.anchored_iff.mpr fun w hw inside => ?_
  rcases List.mem_append.mp hw with named | own
  · have hw : w ∈ sel.places ∨ sel.base?.map RunBase.toPlace = some w := by
      cases v <;> simp [Held.sel?] at hs <;> subst hs
      · exact .inl (List.mem_singleton.mpr (by simpa [Held.targets, Held.basePlace, Held.base] using named))
      · rcases List.mem_append.mp named with target | base
        · exact .inl target
        · exact .inr (congrArg some (List.mem_singleton.mp base).symm)
    rcases formed_reached nd sibs formed hw inside with ⟨q, cross, rest⟩ | ⟨z, start, frozen, below⟩
    · exact ⟨q, by rw [keys]; exact List.mem_append_right _ cross, rest⟩
    · obtain ⟨held, starts, hz, r, stored⟩ := frozen_starts start frozen
      obtain ⟨q, hq, rest⟩ := anchored_reaches wf (known held starts) hz stored frozen below
      exact ⟨q, by rw [keys]; exact List.mem_append_left _ (start_inherited starts hq), rest⟩
  · rw [keys] at own
    rcases List.mem_append.mp own with own | cross
    · obtain ⟨held, starts, mem⟩ := inherited_start nd own
      obtain ⟨q, hq, rest⟩ := Anchors.anchored_iff.mp (known held starts) w (List.mem_append_right _ mem) inside
      exact ⟨q, by rw [keys]; exact List.mem_append_left _ (start_inherited starts hq), rest⟩
    · unfold crossedHandle at cross
      split at cross
      · split at cross
        · cases cross
        · rename_i nf
          rw [List.mem_singleton.mp cross] at inside
          exact absurd inside nf
      · cases cross

/-- A place that leads into a frozen value has a location that holds there,
and the location starts in a frozen value or leads through a handle the
formed reference depends on: the one the place crosses, or one its reference
variable depends on already. -/
theorem source_crosses {p : RPlace Ty}
    (good : Joins.Good (fun _ => True) a) (shared : targetsShared c.tc val s rt c.body act G a = true)
    (wf : rangesWellFormed s = true) (agree : ∀ r : Root, r.isFrozen = false → rt' r = rt r)
    (ready : FirstEvent.Ready c a p) (nd : .deref ∉ (writtenSteps c p).2)
    (saved : ∀ name, p.root = .refParam name →
      rootSel entry act (.refParam name) = rootSel s act (.refParam name))
    (lookup : ∀ (name : String) (x : Sel) (ks : List Place), p.root = .binding name →
      s.root? (.binding act name) = some (x.capture ks) →
      refs.lookup name = none ∨ refs.lookup name = some (some x))
    (fresh : RowEdit.fresh c val entry s rt' act refs p = some sel)
    (paths : Joins.Paths (fun _ => True) (resolve a p))
    (plain : ∀ l ∈ resolve a p, ∀ b id ss cr, l = .cover b id ss cr → machineName id.2 = false)
    (inside : sel.inFrozen = true)
    (located : ∀ g ∈ a.holders, g.invalid = none → ∀ held, s.root? (.binding act g.name) = some held →
      held.intoFrozen = true → c.body.isRef g.name = true → FrozenAt c.tc val s rt c.body act G g held) :
    ∃ l ∈ resolve a p, locHolds c.tc val s act l sel.places sel.base? = true ∧
      ((∃ z, rootSel s act l.known.root = some z ∧ (z.capture []).intoFrozen = true) ∨
        ∃ k q, l.handlePart = some k ∧
          (q ∈ crossedHandle c.tc c.body val s s act refs p ∨
            ∃ r held, holderOf c p = some r ∧ s.root? (.binding act r) = some held ∧ q ∈ held.selectors) ∧
          Reads c.tc val s rt act G q k ∧ (RowEdit.addressTy c.tc s rt q).any c.tc.handle = true ∧
          ∀ w, w ∈ sel.places ∨ sel.base?.map RunBase.toPlace = some w → q.enters s w = true) := by
  by_cases ex : ∃ q, q ∈ crossedHandle c.tc c.body val s s act refs p
  · obtain ⟨q, cross⟩ := ex
    obtain ⟨l, hl, k, hk, reads, handle, holds, enters⟩ :=
      crossed_location good shared wf agree ready nd saved lookup fresh paths plain cross
    exact ⟨l, hl, holds, .inr ⟨k, q, hk, .inl cross, reads, handle, enters⟩⟩
  -- otherwise the place starts in a frozen value
  have starts : ∀ z, SibsO (some z) → startSel c s act refs p = some z → z.inFrozen = true := by
    intro z sibs start
    cases nf : z.inFrozen with
    | true => rfl
    | false =>
      exfalso
      rcases p with ⟨r, steps⟩
      cases cut : beforeContent steps with
      | none =>
        have free : .content ∉ (writtenSteps c ⟨r, steps⟩).2 := by
          intro m
          refine content_of_before cut ?_
          unfold writtenSteps at m
          split at m
          · rename_i eq
            rw [show steps = _ from eq]
            exact List.mem_cons_of_mem _ m
          · exact m
        unfold RowEdit.fresh at fresh
        rw [resolve_split, start_formed saved, start] at fresh
        rw [steps_outside sibs nf nd free (RowEdit.fresh_fold _ _ fresh)] at inside
        cases inside
      | some front =>
        obtain ⟨rest, rfl⟩ := beforeContent_split cut
        obtain ⟨tail, holder, written, q, o, fresh0, raw, _⟩ := cut_fresh nd saved fresh
        have start0 : startSel c s act refs ⟨r, front⟩ = some z := by
          rw [← start]
          unfold startSel
          rw [holder]
        have nd0 : .deref ∉ (writtenSteps c ⟨r, front⟩).2 := fun m =>
          nd (by rw [written]; exact List.mem_append_left _ m)
        have free : .content ∉ (writtenSteps c ⟨r, front⟩).2 := by
          intro m
          refine before_free cut ?_
          unfold writtenSteps at m
          split at m
          · rename_i eq
            rw [show front = _ from eq]
            exact List.mem_cons_of_mem _ m
          · exact m
        have out : (Sel.one q).inFrozen = false := by
          unfold RowEdit.fresh at fresh0
          rw [resolve_split, start_formed (p := ⟨r, front⟩) saved, start0] at fresh0
          exact steps_outside sibs nf nd0 free (RowEdit.fresh_fold _ _ fresh0)
        refine ex ⟨q, ?_⟩
        have nf : q.root.isFrozen = false := out
        simp [crossedHandle, cut, raw, nf]
  cases hh : holderOf c p with
  | none =>
    have hd : .deref ∉ p.steps := by simpa [writtenSteps, hh] using nd
    unfold RowEdit.fresh at fresh
    rw [resolve_split, start_formed saved] at fresh
    have start : startSel c s act refs p = rootSel s act p.root := by simp only [startSel, hh]
    have written : (writtenSteps c p).2 = p.steps := by simp [writtenSteps, hh]
    rw [start, written] at fresh
    have concrete := RowComparison.direct (G := G) hd (RowEdit.fresh_fold _ _ fresh)
    refine ⟨.path p, by rw [RowShares.direct_location hd]; exact List.mem_singleton_self _, concrete.holds, .inl ?_⟩
    cases root : rootSel s act p.root with
    | none =>
      rw [root, RowEdit.freshFold_none] at fresh
      cases fresh
    | some z =>
      have sibs : SibsO (some z) := root ▸ (ov_root_sibs (act := act) wf p.root).1
      exact ⟨z, root, (capture_frozen z []).trans (starts z sibs (start.trans root))⟩
  | some name =>
    obtain ⟨g, found, valid⟩ := ready.1 name hh
    have named : g.name = name := by simpa using List.find?_some found
    have member := List.mem_of_find?_eq_some found
    obtain ⟨steps, rfl, ref⟩ := holder_shape hh
    obtain ⟨z, ks, stored⟩ : ∃ (z : Sel) (ks : List Place), s.root? (.binding act name) = some (z.capture ks) := by
      rcases typed_holder good shared member valid with ⟨held, stored, frozen, _⟩ | ⟨_, _, z, ks, stored, _⟩
      · obtain ⟨z, eq, _⟩ := frozen_start frozen
        rw [named, eq] at stored
        exact ⟨z, _, stored⟩
      · rw [named] at stored
        exact ⟨z, ks, stored⟩
    have sibs := stored_sibs wf stored
    have captured := lookup _ _ _ rfl stored
    have frozen : z.inFrozen = true := by
      refine starts z sibs ?_
      unfold startSel
      rw [hh]
      have oldSel : (z.capture ks).sel? = some z := by cases z <;> rfl
      rcases captured with missing | captured
      · simp [missing, stored, oldSel]
      · simp [captured]
    have no : .deref ∉ steps := by simpa [writtenSteps, hh] using nd
    have walk := RowEdit.fresh_fold _ _ (holder_walk ref stored captured fresh)
    obtain ⟨l, hl, holds, crosses⟩ := located g member valid (z.capture ks) (by rw [named]; exact stored)
      ((capture_frozen z ks).trans frozen) (by rw [named]; exact ref)
    have holds : locHolds c.tc val s act l z.places z.base? = true := by cases z <;> exact holds
    have reached := RowComparison.encloses_steps no walk (RowComparison.encloses_self (st := s) z)
    refine ⟨l.extend steps, ?_, holds_extend (good.holders.paths g member l hl).known holds no walk, ?_⟩
    · simpa [resolve, found] using (List.mem_map.mpr ⟨l, hl, rfl⟩ : l.extend steps ∈ g.targets.map (·.extend steps))
    rcases crosses with ⟨x, root, inner⟩ | ⟨k, q, hk, hq, state, key, handle, enters⟩
    · exact .inl ⟨x, by rw [known_extend]; exact root, inner⟩
    · refine .inr ⟨k, q, handlePart_extend steps hk, .inr ⟨name, _, rfl, stored, hq⟩, reads_iff.mp key, handle, ?_⟩
      have places : ∀ w, w ∈ z.places ∨ z.base?.map RunBase.toPlace = some w → EnteredFrom s q w := by
        intro w hw
        refine entered_iff.mp (enters w ?_)
        cases z <;> exact hw
      have cover : ∀ w, Covered s (some z) w → q.enters s w = true := by
        have reach : ∀ r ∈ ovReach (some z), EnteredFrom s q r := by
          intro r hr
          cases z with
          | one x => rw [ov_reach_one.mp hr]; exact places x (.inl (List.mem_singleton_self x))
          | elems b es =>
            rcases ov_reach_elems.mp hr with mem | ⟨_, rfl⟩
            · exact places r (.inl mem)
            · exact (places b (.inr rfl)).under (ov_covers_below _ _)
        intro w hw
        refine entered_iff.mpr ?_
        rcases hw with above | ⟨r, hr, inner⟩
        · obtain ⟨r, hr, le⟩ := above.reach
          exact (reach r hr).under le
        · exact (reach r hr).trans inner
      intro w hw
      rcases hw with hw | hw
      · exact cover w (reached.1 w hw)
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
        rcases reached.2 b hb with inner | ⟨es, eq⟩
        · exact cover b inner
        · cases eq
          exact entered_iff.mpr (places b (.inr rfl))

end

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s u : Store} {act : ActId}
  {rt rt' : Root → Option Ty} {G : TargetMap} {b : Body Ty} {h : Holder Ty} {held : Held}

/-- Stores with the same frozen values agree at each root of one. -/
theorem frozen_same (same : ∀ x, u.root? (.frozen x) = s.root? (.frozen x)) {r : Root} (h : r.isFrozen = true) :
    u.root? r = s.root? r := by
  cases r with
  | frozen x => exact same x
  | _ => cases h

/-- Store `u` has the frozen values the handles in `s` name and those the
arguments of activation `act` name. -/
def FrozenKept (s u : Store) (act : ActId) : Prop :=
  HandlesKept s u ∧ ∀ name e, s.root? (.binding act (entryName name)) = some e → ∀ q ∈ e.named,
    q.root.isFrozen = true → u.root? q.root = s.root? q.root

/-- What a store keeps of frozen values, one with the same frozen values keeps. -/
theorem FrozenKept.back {w : Store} (kept : FrozenKept s u act)
    (same : ∀ x, w.root? (.frozen x) = u.root? (.frozen x)) : FrozenKept s w act := by
  refine ⟨fun p x held => (same x).trans (kept.1 p x held), fun name e root q hq inside => ?_⟩
  have old := kept.2 name e root q hq inside
  cases eq : q.root with
  | frozen x =>
    rw [eq] at old
    exact (same x).trans old
  | _ => rw [eq] at inside; cases inside

theorem FrozenKept.of_all (same : ∀ x, u.root? (.frozen x) = s.root? (.frozen x)) : FrozenKept s u act :=
  ⟨.of_all same, fun _ _ _ _ _ at_ => frozen_same same at_⟩

/-- The value an argument selects places in is one it names. -/
theorem FrozenKept.argument (kept : FrozenKept s u act) {name : String} {z : Sel}
    (root : rootSel s act (.refParam name) = some z) (inside : z.storage.root.isFrozen = true) :
    u.root? z.storage.root = s.root? z.storage.root := by
  simp only [rootSel] at root
  split at root
  · rename_i p ks at_
    cases root
    exact kept.2 name _ at_ p (by simp [Held.named, Held.targets]) inside
  · rename_i b es ks at_
    cases root
    exact kept.2 name _ at_ b.toPlace (by simp [Held.named, Held.basePlace, Held.base]) inside
  · cases root

/-- A location leads a reference to the same places of a frozen value in
another store with the same parameters and the frozen values handles and
parameters name, where the handle it crosses keeps its place and value. -/
theorem crosses_kept (wf : rangesWellFormed s = true) (kept : FrozenKept s u act)
    (param : ∀ name, rootSel u act (.refParam name) = rootSel s act (.refParam name)) {l : Loc Ty}
    (keys : ∀ k, l.handlePart = some k → k.stateIn b → ∀ q ∈ held.selectors, Reads tc val s rt act G q k →
      (RowEdit.addressTy tc s rt q).any tc.handle = true →
      Reads tc val u rt' act G q k ∧ (RowEdit.addressTy tc u rt' q).any tc.handle = true ∧ u.get? q = s.get? q)
    (old : Crosses tc s rt b act held val G l) : Crosses tc u rt' b act held val G l := by
  obtain ⟨⟨plain, holds⟩, cross⟩ := old
  have nd : .deref ∉ l.known.steps := fun m => plain _ m rfl
  rcases cross with ⟨z, root, inner⟩ | ⟨k, q, hk, hq, state, key, handle, enters⟩
  · have same : rootSel u act l.known.root = rootSel s act l.known.root := by
      cases hr : l.known.root with
      | refParam name => exact param name
      | binding | constant => rfl
      | state name =>
        rw [hr] at root
        simp only [rootSel] at root
        split at root
        · cases root
          cases inner
        · cases root
    have inside : Inside s u (rootSel s act l.known.root) := by
      intro z' hz'
      obtain rfl : z = z' := Option.some.inj (root.symm.trans hz')
      have rooted := under_of_sibs (root ▸ (ov_root_sibs (act := act) wf l.known.root).1)
      have at_ : z.storage.root.isFrozen = true := (capture_frozen z []).symm.trans inner
      cases hr : z.storage.root with
      | frozen x =>
        refine ⟨x, hr ▸ rooted, ?_⟩
        cases start : l.known.root with
        | refParam name =>
          rw [← hr]
          exact kept.argument (start ▸ root) at_
        | binding | constant =>
          rw [start] at root
          cases root
          cases inner
        | state name =>
          rw [start] at root
          simp only [rootSel] at root
          split at root
          · cases root
            cases inner
          · cases root
      | _ => rw [hr] at at_; cases at_
    exact ⟨⟨plain, located_kept nd kept.1 holds (.inl ⟨same, inside⟩)⟩, .inl ⟨z, same.trans root, inner⟩⟩
  · have before := reads_iff.mp key
    obtain ⟨after, handle', value⟩ := keys k hk state q hq before handle
    exact ⟨⟨plain, located_kept nd kept.1 holds (.inr ⟨k, q, hk, before.selects, after.selects, value, enters⟩)⟩,
      .inr ⟨k, q, hk, hq, state, reads_iff.mpr after, handle',
        fun p hp => enters_kept value kept.1 (enters p hp)⟩⟩

/-- A location leads a reference variable to the same places of a frozen value
in another store with the same parameters and the frozen values handles and
parameters name, where each handle the variable depends on keeps its place and value. -/
theorem frozenAt_kept (wf : rangesWellFormed s = true) (kept : FrozenKept s u act)
    (param : ∀ name, rootSel u act (.refParam name) = rootSel s act (.refParam name))
    (nd : ∀ l ∈ h.targets, .deref ∉ l.known.steps)
    (keys : ∀ k ∈ h.supports, k.stateIn b → ∀ q ∈ held.selectors, Reads tc val s rt act G q k →
      (RowEdit.addressTy tc s rt q).any tc.handle = true →
      Reads tc val u rt' act G q k ∧ (RowEdit.addressTy tc u rt' q).any tc.handle = true ∧ u.get? q = s.get? q)
    (old : FrozenAt tc val s rt b act G h held) : FrozenAt tc val u rt' b act G h held := by
  obtain ⟨l, hl, holds, cross⟩ := old
  have now := crosses_kept wf kept param (fun k hk => keys k (List.mem_append_right _
    (List.mem_filterMap.mpr ⟨l, List.mem_append_left _ hl, hk⟩))) ⟨⟨fun _ hx eq => nd l hl (by rw [eq] at hx; exact hx), holds⟩, cross⟩
  exact ⟨l, hl, now.1.2, now.2⟩

/-- What the invariant says of the reference `held` of one reference variable
(`HolderKeys`), where `Entry` tells the arguments' key sets. -/
def KeysOf (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) (b : Body Ty) (act : ActId)
    (G : TargetMap) (Entry : Place → Prop) (h : Holder Ty) (held : Held) : Prop :=
  (∀ q ∈ held.selectors, Entry q ∨
    if q.root.isFrozen then
      ∃ d ∈ h.dependencies, d.selector.stateIn b ∧ FrozenKeyAt tc val s rt act G held.selectors q d.selector
    else ∃ l ∈ h.supports, l.stateIn b ∧ KeyAt tc val s rt act G q l) ∧
    (held.intoFrozen = true → b.isRef h.name = true → FrozenAt tc val s rt b act G h held)

/-- What selects each key set and handle of a reference still does in another
store with the same parameters and the frozen values handles and parameters
name, where each location that selects one outside them still selects it and each handle keeps its value. -/
theorem keysOf_kept {Entry Entry' : Place → Prop} (wf : rangesWellFormed s = true) (kept : FrozenKept s u act)
    (param : ∀ name, rootSel u act (.refParam name) = rootSel s act (.refParam name))
    (nd : ∀ l ∈ h.targets, .deref ∉ l.known.steps) (entries : ∀ q ∈ held.selectors, Entry q → Entry' q)
    (keys : ∀ k ∈ h.supports, k.stateIn b → ∀ q ∈ held.selectors, ∀ v, KeyVals val v →
      Reads tc v s rt act G q k → Reads tc v u rt' act G q k ∧
        ((RowEdit.addressTy tc s rt q).any tc.handle = true →
          (RowEdit.addressTy tc u rt' q).any tc.handle = true ∧ u.get? q = s.get? q))
    (old : KeysOf tc val s rt b act G Entry h held) : KeysOf tc val u rt' b act G Entry' h held := by
  refine ⟨fun q hq => (old.1 q hq).imp (entries q hq) fun sel => ?_, fun inside ref =>
    frozenAt_kept wf kept param nd (fun k hk state q hq reads handle =>
      have ⟨after, more⟩ := keys k hk state q hq val (KeyVals.refl _) reads
      ⟨after, more handle⟩) (old.2 inside ref)⟩
  by_cases nf : q.root.isFrozen = true
  · rw [ite_eq_left nf] at sel ⊢
    obtain ⟨d, hd, state, v, vals, reads⟩ := sel
    refine ⟨d, hd, state, v, vals, (crosses_iff state).mpr (crosses_kept wf kept param
      (fun k hk stateK p hp reads handle => ?_) ((crosses_iff state).mp reads))⟩
    have mem : k ∈ h.supports := List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨d.selector, List.mem_append_right _ (List.mem_map.mpr ⟨d, hd, rfl⟩), hk⟩)
    obtain ⟨after, more⟩ := keys k mem stateK p hp v vals reads
    exact ⟨after, more handle⟩
  · rw [ite_eq_right nf] at sel ⊢
    obtain ⟨l, hl, state, v, vals, reads⟩ := sel
    exact ⟨l, hl, state, v, vals, reads_iff.mpr (keys l hl state q hq v vals (reads_iff.mp reads)).1⟩

/-- A key set or handle of a reference lies in a frozen value, is an
argument's, or is selected by one of the locations the reference stands on. -/
theorem KeysOf.cases {Entry : Place → Prop} (keys : KeysOf tc val s rt b act G Entry h held) {q : Place}
    (hq : q ∈ held.selectors) :
    q.root.isFrozen = true ∨ Entry q ∨ ∃ l ∈ h.supports, l.stateIn b ∧ KeyAt tc val s rt act G q l := by
  by_cases nf : q.root.isFrozen = true
  · exact .inl nf
  · have := keys.1 q hq
    rw [ite_eq_right nf] at this
    exact .inr this

end

/-! ## The locations a written place stands on -/

section
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {P : Loc Ty → Prop} {g h : Holder Ty}

omit [DecidableEq Ty] in
/-- A place read through a reference variable depends on the variable's key
sets. -/
theorem deps_through {r : String} (hr : holderOf c p = some r) (found : a.holders.find? (·.name == r) = some g)
    (has : HasSet P g.dependencies) : HasSet P (dependenciesOf a p) := by
  obtain ⟨rest, rfl, _⟩ := RowBinding.holder_shape hr
  obtain ⟨d, hd, at'⟩ := has
  refine ⟨{ d with target := d.target.extend rest }, ?_, at'⟩
  simp only [dependenciesOf, found]
  exact List.mem_map.mpr ⟨d, hd, rfl⟩

omit [DecidableEq Ty] in
/-- And stands on each location the variable stands on. -/
theorem supports_through {r : String} (hr : holderOf c p = some r) (found : a.holders.find? (·.name == r) = some g)
    (has : Has P g.supports) : Has P (supportsOf a p) := by
  obtain ⟨l, hl, at'⟩ := has
  have sets : ∀ {x : Loc Ty}, x ∈ g.dependencies.map (·.selector) → x ∈ (dependenciesOf a p).map (·.selector) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d', hd', eq⟩ := deps_through hr found (P := (· = d.selector)) ⟨d, hd, rfl⟩
    exact List.mem_map.mpr ⟨d', hd', eq⟩
  rcases List.mem_append.mp hl with set | part
  · exact ⟨l, List.mem_append_left _ (sets set), at'⟩
  · obtain ⟨u, hu, hk⟩ := List.mem_filterMap.mp part
    rcases List.mem_append.mp hu with target | set
    · obtain ⟨rest, rfl, _⟩ := RowBinding.holder_shape hr
      refine ⟨l, List.mem_append_right _ (List.mem_filterMap.mpr ⟨u.extend rest, List.mem_append_left _ ?_,
        handlePart_extend rest hk⟩), at'⟩
      simp only [resolve, found]
      exact List.mem_map.mpr ⟨u, target, rfl⟩
    · exact ⟨l, List.mem_append_right _ (List.mem_filterMap.mpr ⟨u, List.mem_append_right _ (sets set), hk⟩), at'⟩

omit [DecidableEq Ty] in
/-- A holder with the targets and the key sets of a place stands on what the
place does. -/
theorem supports_formed (targets : h.targets = resolve a p)
    (deps : ∀ P, HasSet P (dependenciesOf a p) → HasSet P h.dependencies)
    (has : Has P (supportsOf a p)) : Has P h.supports := by
  obtain ⟨l, hl, at'⟩ := has
  have sets : ∀ {x : Loc Ty}, x ∈ (dependenciesOf a p).map (·.selector) → x ∈ h.dependencies.map (·.selector) := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d', hd', eq⟩ := deps (· = d.selector) ⟨d, hd, rfl⟩
    exact List.mem_map.mpr ⟨d', hd', eq⟩
  rcases List.mem_append.mp hl with set | part
  · exact ⟨l, List.mem_append_left _ (sets set), at'⟩
  · obtain ⟨u, hu, hk⟩ := List.mem_filterMap.mp part
    refine ⟨l, List.mem_append_right _ (List.mem_filterMap.mpr ⟨u, ?_, hk⟩), at'⟩
    rcases List.mem_append.mp hu with target | set
    · exact List.mem_append_left _ (by rw [targets]; exact target)
    · exact List.mem_append_right _ (sets set)

omit [DecidableEq Ty] in
/-- A holder whose key sets include a place's locations and its key sets
stands on what the place does. -/
theorem supports_keys (kept : ∀ P, Has P (resolve a p) ∨ HasSet P (dependenciesOf a p) → HasSet P h.dependencies)
    (has : Has P (supportsOf a p)) : Has P h.supports := by
  obtain ⟨l, hl, at'⟩ := has
  rcases List.mem_append.mp hl with set | part
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp set
    obtain ⟨d', hd', eq⟩ := kept (· = d.selector) (.inr ⟨d, hd, rfl⟩)
    exact ⟨d.selector, eq ▸ Holder.selector_supports hd', at'⟩
  · obtain ⟨u, hu, hk⟩ := List.mem_filterMap.mp part
    have : HasSet (· = u) h.dependencies := by
      rcases List.mem_append.mp hu with target | set
      · exact kept _ (.inl ⟨u, target, rfl⟩)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp set
        exact kept _ (.inr ⟨d, hd, rfl⟩)
    obtain ⟨d', hd', rfl⟩ := this
    exact ⟨l, List.mem_append_right _ (List.mem_filterMap.mpr ⟨d'.selector,
      List.mem_append_right _ (List.mem_map.mpr ⟨d', hd', rfl⟩), hk⟩), at'⟩

omit [DecidableEq Ty] in
/-- A handle a formation records lies outside every frozen value. -/
theorem crossed_outside {tc : TypeCells Ty} {b : Body Ty} {val : Valuation} {st s : Store} {act : ActId}
    {refs : List (String × Option Sel)} {q : Place} (cross : q ∈ crossedHandle tc b val st s act refs p) :
    q.root.isFrozen = false := by
  unfold crossedHandle at cross
  split at cross
  · split at cross
    · cases cross
    · rename_i nf
      rw [List.mem_singleton.mp cross]
      exact Bool.eq_false_iff.mpr nf
  · cases cross

end
end Kernel.FrozenBindings
