module

public import Whitefoot.SiteLaunches
public import Whitefoot.MemberSteps

/-! # The places a captured path selects

A formation fixes the positions of the fields and the logical offsets of
the slots. The direct subscript cell uses the offset itself. Evaluating
the path in a later store still reads each array's descriptor. In contrast,
a projection from an already selected range uses its ordered places alone.
-/

@[expose] public section


namespace Kernel.ReferenceSelection

/-- The descriptors a walk from a selected root needs in a particular store.
Their words need not retain their values. -/
def Readable (st : Store) (ds : List Place) : Prop :=
  ∀ p ∈ ds, ∃ d, descriptor st p = some d

/-- One operand step, from the places before it to those afterwards.
The last index lists the descriptors read by the site interpretation. -/
inductive Hop (v : Valuation) : Sel → StepR String → Sel → List Place → Prop
  | field (p : Place) (i : Nat) : Hop v (.one p) (.field i) (.one (p.below [i])) []
  | index (p : Place) (t : String) (i : Sym) (known : (siteRangeKind t).isSome = true) :
      Hop v (.one p) (.index t i) (.one (p.below (Layout.slotPath (v i)))) [p]
  | range (p : Place) (t : String) (l h : Sym) (known : (siteRangeKind t).isSome = true) :
      Hop v (.one p) (.range t l h)
        (.elems p.run ((offsets (v l) (v h)).map fun i => p.below (Layout.slotPath i))) [p]
  | element (b : RunBase) (ps : List Place) (t : String) (i : Sym) (p : Place)
      (known : (siteRangeKind t).isSome = true) (atIndex : ps[v i]? = some p) :
      Hop v (.elems b ps) (.index t i) (.one p) []
  | slice (b : RunBase) (ps : List Place) (t : String) (l h : Sym)
      (known : (siteRangeKind t).isSome = true) (run : b.keyed = false) :
      Hop v (.elems b ps) (.range t l h) (.elems b ((ps.drop (v l)).take (v h - v l))) []

variable {v : Valuation} {x y z : Sel} {s : StepR String} {ss ts : List (StepR String)}
  {ds es : List Place} {st : Store}

theorem Hop.kept (h : Hop v x s y ds) : isKept s = true := by
  cases h <;> simp_all [isKept, isPlain]

theorem Hop.eval (h : Hop v x s y ds) (reads : Readable st ds) :
    selStep siteCells v st x s = some y := by
  cases h with
  | field => rfl
  | index p t i _ =>
    obtain ⟨⟨n, head, cap⟩, d⟩ := reads p (by simp)
    simp only [selStep, d, Option.bind_some]
    rfl
  | range p t l u _ =>
    obtain ⟨⟨n, head, cap⟩, d⟩ := reads p (by simp)
    simp only [selStep, d, Option.map_some]
    rfl
  | element _ _ _ _ _ _ atIndex => simp [selStep, atIndex]
  | slice _ _ _ _ _ _ run => simp [selStep, run]

/-- A path can be extended at a binding, retaining the selection that
the copied part ended at. -/
inductive Walk (v : Valuation) : Sel → List (StepR String) → Sel → List Place → Prop
  | nil (x : Sel) : Walk v x [] x []
  | cons {x y z : Sel} {s : StepR String} {ss : List (StepR String)} {ds es : List Place} (head : Hop v x s y ds) (tail : Walk v y ss z es) :
      Walk v x (s :: ss) z (ds ++ es)

theorem Walk.append (a : Walk v x ss y ds) (b : Walk v y ts z es) :
    Walk v x (ss ++ ts) z (ds ++ es) := by
  induction a with
  | nil => exact b
  | cons head _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons head (ih b)

theorem Walk.kept (a : Walk v x ss y ds) : ss.all isKept = true := by
  induction a with
  | nil => rfl
  | cons head _ ih => simp [head.kept, ih]

theorem Walk.eval (a : Walk v x ss y ds) (reads : Readable st ds) :
    ss.foldl (fun acc s => acc.bind fun sel => selStep siteCells v st sel s) (some x) = some y := by
  induction a with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.foldl_cons, Option.bind_some, head.eval (st := st)
      (fun p hp => reads p (List.mem_append_left _ hp))]
    exact ih (fun p hp => reads p (List.mem_append_right _ hp))

variable {p : RPlace String} {act : ActId}

theorem Walk.path (a : Walk v x p.steps y ds) (root : rootSel st act p.root = some x)
    (reads : Readable st ds) : concretize siteCells v st act p = some y := by
  unfold concretize
  rw [root]
  exact a.eval reads

/-- Even when the reference is no longer valid, a later successful
selection from the same root cannot give different slots. -/
theorem Walk.identity (a : Walk v x p.steps y ds) (root : rootSel st act p.root = some x)
    (reads : Readable st ds) {later : Store} (same : rootSel later act p.root = some x)
    (success : concretize siteCells v later act p = some z) : y = z :=
  concretize_kept a.kept root same (a.path root reads) success

/-- A saved whole path determines the base of a cover. The suffix may
have acquired offsets from bindings after the header. -/
theorem header {L : Ledger} {key : String} {e : LastBound} {q : TargetPlace}
    (entry : L.headers act key = some e) (whole : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (root : rootSel st act q.place.root = some x) (walk : Walk v x q.place.steps y ds)
    (reads : Readable st ds) : headerTarget L st act key = some y := by
  simp only [headerTarget, entry, Option.bind_some, whole, numbers]
  exact walk.path root reads

theorem pathTargets {L : Ledger} {q : ResolvedPlace} (plain : q.current = none)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (root : rootSel st act q.place.root = some x) (walk : Walk v x q.place.steps y ds)
    (reads : Readable st ds) : formedTargets L st act q = some y.places := by
  simp only [formedTargets, numbers, Option.bind_some, SitePlace.loc, plain, Loc.select,
    walk.path (p := q.place) root reads, Option.map_some]

theorem coverTargets {L : Ledger} {q : ResolvedPlace} {t : CurrentTarget} (cover : q.current = some t)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (saved : headerTarget L st act (targetName t.loop t.holder) = some x)
    (walk : Walk v x t.steps y ds) (reads : Readable st ds) :
    formedTargets L st act q = some y.places := by
  simp only [formedTargets, numbers, Option.bind_some, SitePlace.loc, cover, Loc.select,
    saved, walk.eval reads, Option.map_some]


/-! ## Changing the holder's names -/

def rename (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b ps => .elems ⟨b.toPlace.renamed g, b.keyed⟩ (ps.map (Place.renamed g))

theorem Hop.rename (g : Root → Root) (h : Hop v x s y ds) :
    Hop v (ReferenceSelection.rename g x) s (ReferenceSelection.rename g y) (ds.map (Place.renamed g)) := by
  cases h with
  | field p i => exact .field (p.renamed g) i
  | index p t i k => exact .index (p.renamed g) t i k
  | range p t l u k =>
    simp only [ReferenceSelection.rename, List.map_map]
    exact .range (p.renamed g) t l u k
  | element b ps t i p k atIndex =>
    refine .element _ _ _ _ _ k ?_
    rw [List.getElem?_map, atIndex]
    rfl
  | slice b ps t l u k run =>
    simp only [ReferenceSelection.rename, List.map_take, List.map_drop]
    exact .slice _ _ _ _ _ k run

theorem Walk.rename (g : Root → Root) (a : Walk v x ss y ds) :
    Walk v (ReferenceSelection.rename g x) ss (ReferenceSelection.rename g y) (ds.map (Place.renamed g)) := by
  induction a with
  | nil => exact .nil _
  | cons head _ ih =>
    rw [List.map_append]
    exact .cons (head.rename g) ih

theorem word_renamed {g : Root → Root} (inj : ∀ a b, g a = g b → a = b) (p : Place) (i : Nat) :
    wordAt (st.renamed g) (p.renamed g) i = wordAt st p i := by
  unfold wordAt
  have eq : (p.renamed g).below [i] = (p.below [i]).renamed g := rfl
  rw [eq, Store.get?_renamed inj]
  cases st.get? (p.below [i]) with
  | none => rfl
  | some h => cases h <;> rfl

theorem Readable.rename {g : Root → Root} (inj : ∀ a b, g a = g b → a = b) (h : Readable st ds) :
    Readable (st.renamed g) (ds.map (Place.renamed g)) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  simp only [descriptor, word_renamed inj]
  exact h p hp

/-- Reading the entry copy works even after the parameter itself was rebound. -/
def Holds (h : Held) (x : Sel) : Prop :=
  match h with
  | .ref p _ => x = .one p
  | .range b ps _ => x = .elems b ps
  | .owned _ => False

theorem Holds.entry {h : Held} {r : String} (a : Holds h x)
    (copy : st.root? (.binding act (entryName r)) = some h) :
    rootSel st act (.refParam r) = some x := by
  simp only [rootSel, copy]
  cases h <;> simp [Holds] at a <;> rw [a]

theorem Holds.targets {h : Held} (a : Holds h x) : h.targets = some x.places := by
  cases h <;> simp [Holds] at a <;> rw [a] <;> rfl

theorem Holds.renamed {h : Held} (g : Root → Root) (a : Holds h x) :
    Holds (h.renamed g) (rename g x) := by
  cases h <;> simp [Holds] at a <;> rw [a] <;> rfl

def names (f : Frame SourcePt) := swapOwner f.act (homeIn f.point.inside f.act)

theorem names_inj (f : Frame SourcePt) : ∀ a b, names f a = names f b → a = b := by
  intro a b eq
  simpa only [names, swapOwner_twice] using congrArg (names f) eq

theorem launchLookup {m : Machine SourcePt} {f : Frame SourcePt} {r : String} {h : Held}
    (read : m.store.root? (.binding (homeIn f.point.inside f.act r) r) = some h) :
    (launchStore m f).root? (.binding f.act r) = some (h.renamed (names f)) := by
  let b := Root.binding f.act r
  have raw : m.store.root? (names f b) = some h := by
    simpa [names, b, swapOwner] using read
  have eq := Store.root?_renamed (names_inj f) m.store (names f b)
  rw [raw] at eq
  simp only [names, swapOwner_twice, Option.map_some] at eq
  exact eq

/-- Physical root of a source path. An entry copy is a separate binding
even when the parameter is one of a member's private variables. -/
inductive RootAt (st : Store) (home : String → ActId) : SRoot → Sel → Prop
  | localRoot (r : String) : RootAt st home (.binding r) (.one (Place.binding (home r) r))
  | constant (r : String) : RootAt st home (.constant r) (.one ⟨.constant r, []⟩)
  | parameter (r : String) (h : Held) (x : Sel)
      (copy : st.root? (.binding (home (entryName r)) (entryName r)) = some h)
      (holds : Holds h x) : RootAt st home (.refParam r) x

abbrev owner (f : Frame SourcePt) := homeIn f.point.inside f.act

theorem RootAt.launch {m : Machine SourcePt} {f : Frame SourcePt} {r : SRoot}
    (a : RootAt m.store (owner f) r x) :
    rootSel (launchStore m f) f.act r = some (rename (names f) x) := by
  cases a with
  | localRoot r =>
    have eq : names f (.binding (owner f r) r) = .binding f.act r := by
      have h : names f (.binding f.act r) = .binding (owner f r) r := by
        simp [names, owner, swapOwner]
      rw [← h]
      exact swapOwner_twice _ _ _
    simp [rootSel, rename, Place.renamed, Place.binding, eq]
  | constant => rfl
  | parameter r h x copy held => exact (held.renamed _).entry (launchLookup copy)

theorem rename_places (g : Root → Root) (x : Sel) :
    (rename g x).places = x.places.map (Place.renamed g) := by
  cases x <;> rfl

/-- A path's captured symbols can be read under a different valuation
when the part used by that path has been retained. -/
theorem Hop.revalue {w : Valuation} (a : Hop v x s y ds)
    (same : ∀ i ∈ s.syms, v i = w i) : Hop w x s y ds := by
  cases a with
  | field => exact .field _ _
  | index p t i k =>
    rw [same i (by simp [StepR.syms])]
    exact .index _ _ _ k
  | range p t l u k =>
    rw [same l (by simp [StepR.syms]), same u (by simp [StepR.syms])]
    exact .range _ _ _ _ k
  | element b ps t i p k atIndex =>
    rw [same i (by simp [StepR.syms])] at atIndex
    exact .element _ _ _ _ _ k atIndex
  | slice b ps t l u k run =>
    rw [same l (by simp [StepR.syms]), same u (by simp [StepR.syms])]
    exact .slice _ _ _ _ _ k run

theorem Walk.revalue {w : Valuation} (a : Walk v x ss y ds)
    (same : ∀ i ∈ ss.flatMap StepR.syms, v i = w i) : Walk w x ss y ds := by
  induction a with
  | nil => exact .nil _
  | cons head _ ih =>
    rw [List.flatMap_cons] at same
    exact .cons (head.revalue (fun i hi => same i (List.mem_append_left _ hi)))
      (ih (fun i hi => same i (List.mem_append_right _ hi)))

/-- At a copy the old walk is retained. Only the extension starts at
the places the actual operand supplied. -/
theorem Walk.extend {w : Valuation} (a : Walk v x ss y ds)
    (same : ∀ i ∈ ss.flatMap StepR.syms, v i = w i)
    (suffix : Walk w y ts z es) : Walk w x (ss ++ ts) z (ds ++ es) :=
  (a.revalue same).append suffix

/-- The header key used by a cover belongs to the variable which crossed
the header, even after another variable copied that reference. -/
inductive Route (L : Ledger) (act : ActId) (q : TargetPlace) : SRoot → Sel → Sel → List Place → Prop
  | path {x y : Sel} {ds : List Place} {v : Valuation} (plain : q.current = none)
      (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
      (walk : Walk v x q.place.steps y ds) : Route L act q q.place.root x y ds
  | cover {x y z : Sel} {ds es : List Place} {v w : Valuation} (t : CurrentTarget) (e : LastBound) (base : TargetPlace)
      (current : q.current = some t) (entry : L.headers act (targetName t.loop t.holder) = some e)
      (whole : e.whole = some base)
      (saved : offsetValues (base.offsets.map (launchOffset L act)) = some v)
      (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some w)
      (first : Walk v x base.place.steps y ds) (last : Walk w y t.steps z es) :
      Route L act q base.place.root x z (ds ++ es)

theorem Route.select {m : Machine SourcePt} {f : Frame SourcePt} {L : Ledger}
    {q : ResolvedPlace} {r : SRoot} (a : Route L f.act q.toTargetPlace r x y ds)
    (root : RootAt m.store (owner f) r x) (reads : Readable m.store ds) :
    formedTargets L (launchStore m f) f.act q = some (y.places.map (Place.renamed (names f))) := by
  rw [← rename_places]
  cases a with
  | path plain numbers walk =>
    exact pathTargets plain numbers root.launch (walk.rename _) (reads.rename (names_inj f))
  | cover t e base current entry whole saved numbers first last =>
    have old := header entry whole saved root.launch (first.rename (names f))
      (Readable.rename (names_inj f) (st := m.store) (fun p hp => reads p (List.mem_append_left _ hp)))
    exact coverTargets current numbers old (last.rename (names f))
      (Readable.rename (names_inj f) (st := m.store) (fun p hp => reads p (List.mem_append_right _ hp)))

end Kernel.ReferenceSelection
