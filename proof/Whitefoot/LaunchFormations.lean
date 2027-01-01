module

public import Whitefoot.LaunchKeys

/-! # The path a formation records and the selection it continues [REF-1]

A whole path numbers its selectors in path order. A row that forms a
reference through another one keeps that path and those numbers as an
initial segment. Its walk therefore continues from the selection of the
earlier reference, and only the added steps use numbers read at this row. -/

@[expose] public section


namespace Kernel.LaunchTarget

/-- The symbols along the path are the positions in the offset list,
both ends of a range included. -/
def InOrder (q : TargetPlace) : Prop :=
  q.place.steps.flatMap StepR.syms = (List.range q.offsets.length).map fun i => Sym.«at» i

/-- The second path adds steps and offsets to the first. -/
def Extends (q r : TargetPlace) : Prop :=
  ∃ added os, r.place = ⟨q.place.root, q.place.steps ++ added⟩ ∧ r.offsets = q.offsets ++ os ∧
    r.current = none ∧ (InOrder q → InOrder r)

private theorem Extends.refl {q : TargetPlace} (clear : q.current = none) : Extends q q := by
  refine ⟨[], [], ?_, ?_, clear, id⟩
  · exact congrArg (RPlace.mk q.place.root) (List.append_nil _).symm
  · exact (List.append_nil _).symm

private theorem Extends.trans {q r u : TargetPlace} (h : Extends q r) (k : Extends r u) : Extends q u := by
  obtain ⟨a, os, place, off, _, order⟩ := h
  obtain ⟨b, ps, place', off', clear, order'⟩ := k
  refine ⟨a ++ b, os ++ ps, ?_, ?_, clear, fun z => order' (order z)⟩
  · rw [place', place, ← List.append_assoc]
  · rw [off', off, List.append_assoc]

private theorem stepClear {q : ResolvedPlace} {a : StepR String} {os : List SiteOffset} {ty : Option MT}
    (clear : q.current = none) : (q.step a os ty).current = none := by
  simp [ResolvedPlace.step, clear]

private theorem extendStep {q : ResolvedPlace} {a : StepR String} {os : List SiteOffset} {ty : Option MT}
    (clear : q.current = none)
    (numbered : a.syms = (List.range os.length).map fun i => Sym.«at» (q.offsets.length + i)) :
    Extends q.toTargetPlace (q.step a os ty).toTargetPlace := by
  have place : (q.step a os ty).place = ⟨q.place.root, q.place.steps ++ [a]⟩ := by
    simp [ResolvedPlace.step, clear]
  refine ⟨[a], os, place, rfl, stepClear clear, ?_⟩
  intro old
  have before : q.place.steps.flatMap StepR.syms =
      (List.range q.offsets.length).map fun i => Sym.«at» i := old
  have last : [a].flatMap StepR.syms =
      ((List.range os.length).map fun i => q.offsets.length + i).map fun i => Sym.«at» i := by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    exact numbered
  unfold InOrder
  rw [place]
  change (q.place.steps ++ [a]).flatMap StepR.syms =
    (List.range (q.offsets ++ os).length).map fun i => Sym.«at» i
  rw [List.flatMap_append, List.length_append, List.range_add, List.map_append, before, last]

private theorem stepsExtend {d : FnReads} {p : SPos} {entry : Bool} {start result : ResolvedPlace}
    {steps : List Tree} (read : d.selectSteps p entry start steps = some result)
    (clear : start.current = none) : Extends start.toTargetPlace result.toTargetPlace := by
  induction steps generalizing start with
  | nil =>
    rw [FnReads.selectSteps] at read
    cases read
    exact .refl clear
  | cons s rest ih =>
    rw [FnReads.selectSteps] at read
    split at read
    · obtain ⟨⟨i, ty⟩, _, more⟩ := Option.bind_eq_some_iff.mp read
      have tail := ih more (stepClear clear)
      refine Extends.trans (extendStep clear ?_) tail
      exact rfl
    · split at read
      · have tail := ih read (stepClear clear)
        refine Extends.trans (extendStep clear ?_) tail
        exact rfl
      · contradiction
    · split at read
      · split at read
        · have tail := ih read (stepClear clear)
          refine Extends.trans (extendStep clear ?_) tail
          exact rfl
        · contradiction
      · contradiction

private theorem readExtend {d : FnReads} {p : SPos} {t : Tree} {entry : Bool}
    {target : Option TargetPlace} {result : ResolvedPlace}
    (read : d.readFrom p t target entry = some result)
    (old : ∀ q, target = some q → q.current = none) :
    ∃ start : TargetPlace, (target = some start ∨ ∃ x, start = { place := ⟨x, []⟩ }) ∧
      Extends start result.toTargetPlace := by
  unfold FnReads.readFrom at read
  split at read
  · obtain ⟨r, _, steps⟩ := Option.bind_eq_some_iff.mp read
    split at steps
    · cases steps
      exact ⟨{ place := ⟨.binding r, []⟩ }, .inr ⟨_, rfl⟩, .refl rfl⟩
    · split at steps
      · obtain ⟨q, base, more⟩ := Option.bind_eq_some_iff.mp steps
        exact ⟨q, .inl base, stepsExtend more (old q base)⟩
      · split at steps <;> first
          | contradiction
          | exact ⟨{ place := ⟨.binding r, []⟩ }, .inr ⟨_, rfl⟩, stepsExtend steps rfl⟩
  · contradiction

private theorem selectionExtend {d : FnReads} {p : SPos} {r : String} {t : Formation}
    {target : Option TargetPlace} {result : ResolvedPlace}
    (read : d.selection p r t target = some result)
    (old : ∀ q, target = some q → q.current = none) :
    ∃ start : TargetPlace, (target = some start ∨ ∃ x, start = { place := ⟨x, []⟩ }) ∧
      Extends start result.toTargetPlace := by
  cases t with
  | ordinary place =>
    cases place with
    | none => simp [FnReads.selection] at read
    | some tree =>
      change d.readFrom p tree target = some result at read
      exact readExtend read old
  | payload base v j =>
    unfold FnReads.selection at read
    obtain ⟨q, path, rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨start, source, ext⟩ := readExtend path old
    have clear : q.current = none := by
      obtain ⟨_, _, _, _, clear, _⟩ := ext
      exact clear
    refine ⟨start, source, Extends.trans ext (extendStep clear ?_)⟩
    exact rfl
  | state =>
    simp only [FnReads.selection, Option.some.injEq] at read
    subst result
    exact ⟨{ place := ⟨.state (referentName r), []⟩ }, .inr ⟨_, rfl⟩, .refl rfl⟩

private theorem countedLength {g : SiteOffset → Option Nat} {os : List SiteOffset} {ns : List Nat}
    (read : os.mapM g = some ns) : ns.length = os.length := by
  induction os generalizing ns with
  | nil =>
    rw [List.mapM_nil] at read
    exact (congrArg List.length (Option.some.inj read)).symm
  | cons o os ih =>
    rw [List.mapM_cons] at read
    change ((g o).bind fun n => (os.mapM g).bind fun rest => some (n :: rest)) = some ns at read
    obtain ⟨n, _, more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rest, last, eq⟩ := Option.bind_eq_some_iff.mp more
    rw [← Option.some.inj eq, List.length_cons, List.length_cons, ih last]

private theorem countedTail {g : SiteOffset → Option Nat} (lit : ∀ n, g (.lit n) = some n)
    {xs ns : List Nat} {os : List SiteOffset}
    (read : (xs.map SiteOffset.lit ++ os).mapM g = some ns) : ∃ ks, ns = xs ++ ks := by
  induction xs generalizing ns with
  | nil => exact ⟨ns, rfl⟩
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append, List.mapM_cons, lit] at read
    change (((xs.map SiteOffset.lit ++ os).mapM g).bind fun rest => some (x :: rest)) = some ns at read
    obtain ⟨rest, more, eq⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ks, tail⟩ := ih more
    exact ⟨ks, by rw [← Option.some.inj eq, tail, List.cons_append]⟩

/-- The new whole path continues the one its row goes through, with that
path's numbers first. A formation from a root starts with neither. -/
theorem wholeExtends {w : RefFlow} {n : FlowNode} {st : Store} {f : Frame SourcePt}
    {now : String → LastBound} {r : String} {t : Formation} {q : TargetPlace}
    (forms : (w.reads.stepAt w.names n).forms.lookup r = some t)
    (bound : (w.binds n st f now r).whole = some q)
    (old : ∀ x b, (now x).whole = some b → b.current = none) :
    ∃ start : TargetPlace,
      ((∃ x, t.base?.bind (through? w.reads.f n.1) = some x ∧ (now x).whole = some start) ∨
        ∃ x, start = { place := ⟨x, []⟩ }) ∧
      ∃ added, q.place = ⟨start.place.root, start.place.steps ++ added⟩ ∧
        (∀ xs : List Nat, start.offsets = xs.map SiteOffset.lit →
          ∃ ks : List Nat, q.offsets = (xs ++ ks).map SiteOffset.lit) ∧
        (InOrder start → InOrder q) := by
  dsimp only [RefFlow.binds] at bound
  simp only [forms] at bound
  obtain ⟨resolved, read, counted⟩ := Option.bind_eq_some_iff.mp bound
  have through : ∀ b, (((t.base?.bind (through? w.reads.f n.1)).map (w.leaves n now)).bind (·.whole)) = some b →
      ∃ x, t.base?.bind (through? w.reads.f n.1) = some x ∧ (now x).whole = some b := by
    intro b found
    obtain ⟨e, fromName, whole⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨name, base, eq⟩ := Option.map_eq_some_iff.mp fromName
    subst e
    exact ⟨name, base, whole⟩
  obtain ⟨start, source, added, os, place, offs, _, order⟩ := selectionExtend read (by
    intro b found
    obtain ⟨x, _, whole⟩ := through b found
    exact old x b whole)
  unfold TargetPlace.counted at counted
  obtain ⟨ns, numbers, eq⟩ := Option.map_eq_some_iff.mp counted
  subst q
  refine ⟨start, source.imp (through start) id, added, place, ?_, ?_⟩
  · intro xs lits
    rw [offs, lits] at numbers
    obtain ⟨ks, eq⟩ := countedTail (fun _ => rfl) numbers
    exact ⟨ks, congrArg (List.map SiteOffset.lit) eq⟩
  · intro before
    have after := order before
    change resolved.place.steps.flatMap StepR.syms =
      (List.range (ns.map SiteOffset.lit).length).map fun i => Sym.«at» i
    rw [List.length_map, countedLength numbers]
    exact after

/-- The valuation of a path whose offsets are all literals. -/
def numbersAs (xs : List Nat) : Valuation := fun s =>
  match s with
  | .at i => xs[i]?.getD 0
  | _ => 0

theorem literalValues (xs : List Nat) (L : Ledger) (a : ActId) :
    offsetValues ((xs.map SiteOffset.lit).map (launchOffset L a)) = some (numbersAs xs) := by
  rw [offsetValues, literals]
  rfl

/-- Walk the extended path from the selection of the earlier reference.
The later numbers cannot change a selector of the inherited steps. -/
theorem wholeSelects {start q : TargetPlace} {added : List (StepR String)} {xs : List Nat}
    (ks : List Nat) (st : Store) (act : ActId)
    (place : q.place = ⟨start.place.root, start.place.steps ++ added⟩)
    (order : InOrder start) (lits : start.offsets = xs.map SiteOffset.lit) :
    concretize siteCells (numbersAs (xs ++ ks)) st act q.place =
      added.foldl (ovStep siteCells (numbersAs (xs ++ ks)) st)
        (concretize siteCells (numbersAs xs) st act start.place) := by
  have prior : concretize siteCells (numbersAs (xs ++ ks)) st act start.place =
      concretize siteCells (numbersAs xs) st act start.place := by
    apply concretize_congr
    intro s mem
    have symbols : start.place.steps.flatMap StepR.syms =
        (List.range start.offsets.length).map fun i => Sym.«at» i := order
    rw [symbols, lits, List.length_map] at mem
    obtain ⟨i, inside, eq⟩ := List.mem_map.mp mem
    subst s
    change (xs ++ ks)[i]?.getD 0 = xs[i]?.getD 0
    rw [List.getElem?_append_left (List.mem_range.mp inside)]
  rw [place, ← prior]
  change (start.place.steps ++ added).foldl (ovStep siteCells (numbersAs (xs ++ ks)) st)
    (rootSel st act start.place.root) = _
  rw [List.foldl_append]
  rfl

/-- Every whole path on the selected execution numbers its selectors in
path order, through any number of copies and projections. -/
theorem _root_.Kernel.Ledger.OnPrefix.wholeOrder
    {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    {d : FnReads} {a : ActId} {r : String} {q : TargetPlace}
    (path : ((history (ms n)).now d a r).whole = some q) : InOrder q := by
  induction n using Nat.strongRecOn generalizing d a r q with
  | ind n ih =>
    rcases (h.wholeOrigin path).2 with param | ⟨i, lt, f, w, tree, _, _, forms, bound⟩
    · subst q
      exact rfl
    have before := h.cut (Nat.le_of_lt lt)
    obtain ⟨start, source, added, _, _, order⟩ :=
      wholeExtends forms bound fun _ _ whole => (before.wholePath whole).1
    apply order
    rcases source with ⟨x, _, whole⟩ | ⟨x, eq⟩
    · exact ih i lt before whole
    · subst start
      exact rfl

/-- At its defining row a whole path selects what its added steps select
from the path of the reference it was formed through, in any store. The
numbers are the same for every ledger and activation that reads them. -/
theorem _root_.Kernel.Ledger.OnPrefix.wholeStep
    {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {src : Nat → StepSource}
    {n : Nat} {history : Machine SourcePt → Ledger} (h : Ledger.OnPrefix c env ms src n history)
    {d : FnReads} {a : ActId} {r : String} {q : TargetPlace}
    (path : ((history (ms n)).now d a r).whole = some q) :
    q = { place := ⟨.refParam r, []⟩ } ∨
      ∃ i < n, ∃ g w t start, ∃ added : List (StepR String), ∃ v u : Valuation,
        rowFrame? (ms i) (src i) = some g ∧
        flowOf c.code.base.params c.code.base.source g.point = some w ∧
        (w.reads.stepAt w.names (w.nodeAt g.point)).forms.lookup r = some t ∧
        ((∃ x, t.base?.bind (through? w.reads.f (w.nodeAt g.point).1) = some x ∧
            ((history (ms i)).now w.reads g.act x).whole = some start) ∨
          ∃ x, start = { place := ⟨x, []⟩ }) ∧
        (∀ L b, offsetValues (start.offsets.map (launchOffset L b)) = some v ∧
          offsetValues (q.offsets.map (launchOffset L b)) = some u) ∧
        ∀ st act, concretize siteCells u st act q.place =
          added.foldl (ovStep siteCells u st) (concretize siteCells v st act start.place) := by
  rcases (h.wholeOrigin path).2 with param | ⟨i, lt, f, w, tree, row, flow, forms, bound⟩
  · exact .inl param
  right
  have before := h.cut (Nat.le_of_lt lt)
  obtain ⟨start, source, added, place, offsets, _⟩ :=
    wholeExtends forms bound fun _ _ whole => (before.wholePath whole).1
  have known : (∃ xs : List Nat, start.offsets = xs.map SiteOffset.lit) ∧ InOrder start := by
    rcases source with ⟨x, _, whole⟩ | ⟨x, eq⟩
    · exact ⟨(before.wholeOrigin whole).1, before.wholeOrder whole⟩
    · subst start
      exact ⟨⟨[], rfl⟩, rfl⟩
  obtain ⟨⟨xs, lits⟩, order⟩ := known
  obtain ⟨ks, later⟩ := offsets xs lits
  refine ⟨i, lt, f, w, tree, start, added, numbersAs xs, numbersAs (xs ++ ks), row, flow, forms, source, ?_, ?_⟩
  · intro L b
    rw [lits, later]
    exact ⟨literalValues xs L b, literalValues (xs ++ ks) L b⟩
  · intro st act
    exact wholeSelects ks st act place order lits

#print axioms Ledger.OnPrefix.wholeOrder
#print axioms Ledger.OnPrefix.wholeStep

end Kernel.LaunchTarget
