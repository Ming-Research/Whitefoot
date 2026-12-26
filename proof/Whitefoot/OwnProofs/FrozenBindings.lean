import Whitefoot.OwnProofs.FrozenLocations
import Whitefoot.OwnProofs.KeySetEdges
import Whitefoot.OwnProofs.SelectorIdentities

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

namespace Kernel.FrozenBindings

open Joins RowTail KeySets FrozenLocations RowBinding

section
variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
theorem beforeContent_at : ∀ {ss rest : List (StepR Ty)}, .content ∉ ss →
    beforeContent (ss ++ .content :: rest) = some ss
  | [], _, _ => rfl
  | a :: ss, rest, no => by
    have more : beforeContent (ss ++ .content :: rest) = some ss :=
      beforeContent_at fun m => no (List.mem_cons_of_mem _ m)
    cases a <;> first | exact absurd List.mem_cons_self no | simp [beforeContent, more]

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
/-- A location up to its handle starts where the location does. -/
theorem handle_root {l k : Loc Ty} (h : l.handlePart = some k) : k.known.root = l.known.root := by
  cases l with
  | path p =>
    obtain ⟨front, _, rfl⟩ := Option.map_eq_some_iff.mp (show (beforeContent p.steps).map _ = some k from h)
    rfl
  | cover a t suf crossed =>
    simp only [Loc.handlePart] at h
    split at h
    · cases h
      rfl
    · split at h
      · cases h
        rfl
      · obtain ⟨front, _, rfl⟩ := Option.map_eq_some_iff.mp h
        rfl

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
theorem holds_extend {l : Loc Ty} {x y : Sel} {ss : List (StepR Ty)} (resolved : Resolved l)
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
    refine ⟨.path p, ?_, placed, fun _ _ _ _ eq => by cases eq, holds, w.known, rfl, typed⟩
    show (beforeContent (p.steps ++ .content :: rest)).map _ = _
    rw [beforeContent_at free]
    rfl
  | cover b id ss cr =>
    have none : beforeContent b.steps = none := beforeContent_none free
    by_cases hc : cr.content = true
    · have name : machineName ("$handle" ++ id.2) = true := by
        have h : ("$handle" ++ id.2).startsWith "$" = true := by
          rw [String.startsWith_string_iff, String.toList_append]
          exact ⟨['h', 'a', 'n', 'd', 'l', 'e'] ++ id.2.toList, rfl⟩
        unfold machineName
        exact Bool.or_eq_true_iff.mpr (Or.inl h)
      refine ⟨.cover b (id.1, "$handle" ++ id.2) [] {}, ?_, placed, ?_, holds, w.known, own_below name, typed⟩
      · simp only [Loc.extend, Loc.handlePart, none, hc, ite_true]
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
      have inner : .content ∉ ss := Joins.no_content (tc := tc) (v := val) (st := s) (o := some start)
        (ts := [q]) (base := Option.none) (fun x hx eq => w.resolved (eq ▸ hx))
        (by rw [raw]; exact (RowComparison.encloses_self (.one q)).outside) (.inl (List.mem_singleton_self q)) nf
      have suffix := placed_of w.resolved partsBelow
      refine ⟨.cover b id ss cr, ?_, placed, ?_, holds, w.known, ?_, typed⟩
      · simp only [Loc.extend, Loc.handlePart, none, hc, Bool.false_eq_true, ite_false, beforeContent_at inner,
          Option.map_some]
      · rintro _ _ _ _ eq
        cases eq
        exact suffix
      · have mapped : G.atKey q id = some start := (atKey_other (plain b id ss cr rfl)).trans map
        have capture' : walk.matchesCapture ss [q] none = true := capture
        have below := w.suffix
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
  have tail : .deref ∉ (.content :: rest : List (StepR Ty)) := by
    intro m
    refine nd ?_
    unfold writtenSteps
    split
    · rename_i head tail _ eq
      have eq' : front ++ .content :: rest = head :: tail := eq
      cases front with
      | nil =>
        have eq'' := (List.cons.inj eq').2
        rw [← eq'']
        exact (List.mem_cons.mp m).resolve_left (by simp)
      | cons b front =>
        rw [← (List.cons.inj eq').2]
        exact List.mem_append_right _ m
    · exact List.mem_append_right _ m
  have holder : holderOf c ⟨r, front ++ .content :: rest⟩ = holderOf c ⟨r, front⟩ :=
    FirstEvent.holder_extend c ⟨r, front⟩ _ tail
  have steps : (writtenSteps c ⟨r, front ++ .content :: rest⟩).2 =
      (writtenSteps c ⟨r, front⟩).2 ++ .content :: rest := by
    unfold writtenSteps
    rw [holder]
    cases hh : holderOf c ⟨r, front⟩ with
    | none => rfl
    | some x =>
      obtain ⟨more, eq, _⟩ := holder_shape hh
      cases eq
      rfl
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
  simp only [stepTy] at enters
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
    refine ⟨.path p, by simp [direct_location hd], concrete.holds, .inl ?_⟩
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
    obtain ⟨z, ks, stored⟩ : ∃ z ks, s.root? (.binding act name) = some (z.capture ks) := by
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

/-- A location leads a reference variable to the same places of a frozen value
in another store with the same frozen values and parameters, where each handle
the variable depends on keeps its place and value. -/
theorem frozenAt_kept (wf : rangesWellFormed s = true)
    (frozen : ∀ x, u.root? (.frozen x) = s.root? (.frozen x))
    (param : ∀ name, rootSel u act (.refParam name) = rootSel s act (.refParam name))
    (nd : ∀ l ∈ h.targets, .deref ∉ l.known.steps)
    (keys : ∀ k ∈ h.supports, k.stateIn b → ∀ q ∈ held.selectors, Reads tc val s rt act G q k →
      (RowEdit.addressTy tc s rt q).any tc.handle = true →
      Reads tc val u rt' act G q k ∧ (RowEdit.addressTy tc u rt' q).any tc.handle = true ∧ u.get? q = s.get? q)
    (old : FrozenAt tc val s rt b act G h held) : FrozenAt tc val u rt' b act G h held := by
  obtain ⟨l, hl, holds, cross⟩ := old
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
    have inside : Inside (rootSel s act l.known.root) := by
      intro z' hz'
      obtain rfl : z = z' := Option.some.inj (root.symm.trans hz')
      have rooted := under_of_sibs (root ▸ (ov_root_sibs (act := act) wf l.known.root).1)
      have at_ : z.storage.root.isFrozen = true := (capture_frozen z []).symm.trans inner
      cases hr : z.storage.root with
      | frozen x => exact ⟨x, hr ▸ rooted⟩
      | _ => rw [hr] at at_; cases at_
    exact ⟨l, hl, located_kept (nd l hl) frozen holds (.inl ⟨same, inside⟩), .inl ⟨z, same.trans root, inner⟩⟩
  · have mem : k ∈ h.supports :=
      List.mem_append_right _ (List.mem_filterMap.mpr ⟨l, List.mem_append_left _ hl, hk⟩)
    have before := reads_iff.mp key
    obtain ⟨after, handle', value⟩ := keys k mem state q hq before handle
    exact ⟨l, hl, located_kept (nd l hl) frozen holds (.inr ⟨k, q, hk, before.selects, after.selects, value, enters⟩),
      .inr ⟨k, q, hk, hq, state, reads_iff.mpr after, handle',
        fun p hp => (enters_same value frozen).trans (enters p hp)⟩⟩

end
end Kernel.FrozenBindings
