module

public import Whitefoot.OwnProofs.NamedSelections
public import Whitefoot.OwnProofs.NamedPrefixes

/-! # The binding used by an ordered access

A lookup uses the home of the requested name. Mapping the outer option
preserves the distinction between absence and a failed last binding.
-/

@[expose] public section


namespace Kernel.MemberSelections

variable {Ty : Type} {g : Root → Root} {ok : Held → Prop} {s t entry source : Store}
  {locate : String → ActId} {base : ActId}

theorem memberRoots {m : Machine SourcePt} {xs ys : List (ActId × MemberAt)} {a : ActId} {w : MemberAt}
    (running : m.running = xs ++ (a, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom a y)
    (x : String) :
    viewNames m.running (.binding (w.home a x) x) = .binding w.base x := by
  have h := congrArg Place.root (home running apart x)
  simpa only [MemberAt.place, Place.binding, Place.renamed, ite_true] using h

theorem formation (start : NamedAs g ok entry source) (seen : NamedAs g ok s t)
    (inj : ∀ a b, g a = g b → a = b)
    (eq : ∀ n, g (.binding (locate n) n) = .binding base n) (x : SRoot) :
    NamedAs g ok (formationStore entry s (rootAct locate base x) x)
      (formationStore source t base x) := by
  cases x with
  | refParam n =>
    simp only [formationStore, rootAct, ← eq (entryName n), start.root]
    exact seen.setRoot inj _ _ (start.held _)
  | _ => exact seen

theorem record (ts : List Place) (b : Option RunBase) :
    recordSel (ts.map (Place.renamed g)) (b.map fun x => ⟨x.toPlace.renamed g, x.start⟩) =
      (recordSel ts b).map (renamed g) := by
  cases b with
  | some => rfl
  | none =>
    cases ts with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl

theorem latest (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
    {a : ActId} {x : String} (eq : g (.binding a x) = .binding base x) (es : List RowEvent) :
    (boundSoFar base (es.map (RowEvent.renamed g))).lookup x =
      ((boundSoFar a es).lookup x).map (Option.map (renamed g)) := by
  rw [← List.reverse_reverse es]
  generalize es.reverse = rev
  induction rev with
  | nil => rfl
  | cons e rev ih =>
    rw [List.reverse_cons, List.map_append]
    unfold boundSoFar at ih ⊢
    rw [List.foldl_append, List.foldl_append]
    cases e with
    | access => exact ih
    | refBind r ts b =>
      cases r with
      | binding c y =>
        obtain ⟨d, hd⟩ := names.binding c y
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, RowEvent.renamed, hd]
        by_cases xy : x = y
        · subst y
          have same : d = base ↔ c = a := by
            constructor
            · intro e
              subst d
              exact (Root.binding.inj (inj _ _ (hd.trans eq.symm))).1
            · intro e
              subst c
              exact (Root.binding.inj (hd.symm.trans eq)).1
          by_cases ca : c = a
          · simp [ca, same.mpr ca, record]
          · simpa only [beq_iff_eq, ca, mt same.mp ca, ite_false] using ih
        · have miss : (x == y) = false := by simp [xy]
          cases h : c == a <;> cases k : d == base <;>
            simp only [Bool.false_eq_true, ite_true, ite_false, List.lookup, miss] <;> exact ih
      | _ => simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, RowEvent.renamed,
          names.constant, names.word, names.state, names.frozen]; exact ih

theorem resolve (seen : NamedAs g ok s t) (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
    (eq : ∀ n, g (.binding (locate n) n) = .binding base n)
    {left right : Sel → StepR Ty → Option Sel}
    (along : ∀ x a, right (renamed g x) a = (left x a).map (renamed g))
    (b : Body Ty) (es : List RowEvent) (p : RPlace Ty) :
    resolvePlaceWith right b t base (boundSoFar base (es.map (RowEvent.renamed g))) p =
      (resolvePlaceWith left b s (rootAct locate base p.root)
        (boundSoFar (rootAct locate base p.root) es) p).map (renamed g) := by
  obtain ⟨r, steps⟩ := p
  have direct : ∀ x : SRoot, ∀ rest : List (StepR Ty),
      rest.foldl (fun acc a => acc.bind fun z => right z a) (rootSel t base x) =
      (rest.foldl (fun acc a => acc.bind fun z => left z a)
        (rootSel s (rootAct locate base x) x)).map (renamed g) := by
    intro x rest
    rw [root seen names eq]
    exact walk along _ _
  cases r with
  | binding x =>
    cases steps with
    | nil => exact direct (.binding x) []
    | cons a rest =>
      cases a with
      | deref =>
        simp only [resolvePlaceWith, rootAct]
        split
        · have start :
              (match (boundSoFar base (es.map (RowEvent.renamed g))).lookup x with
               | some z => z
               | none => (t.root? (.binding base x)).bind Held.sel?) =
              (match (boundSoFar (locate x) es).lookup x with
               | some z => z
               | none => (s.root? (.binding (locate x) x)).bind Held.sel?).map (renamed g) := by
            rw [latest names inj (eq x), ← eq x, seen.root]
            cases (boundSoFar (locate x) es).lookup x with
            | some => rfl
            | none =>
              cases s.root? (.binding (locate x) x) with
              | none => rfl
              | some h => cases h <;> rfl
          refine Eq.trans ?_ (walk along rest _)
          exact congrArg (fun z => rest.foldl (fun acc a => acc.bind fun y => right y a) z) start
        · exact direct (.binding x) (.deref :: rest)
      | _ => exact direct (.binding x) _
  | _ => exact direct _ steps

#print axioms memberRoots
#print axioms formation
#print axioms latest
#print axioms resolve

end Kernel.MemberSelections

namespace Kernel.NamedRows

open MemberSelections

/-- Keep the actual attempt and its index with every prefix selection.
The valuation is the same on both sides, including at the empty prefix. -/
theorem selectionBefore {T : Type} {g ok D C R entry source r u}
    (pair : NamedRows g ok D C R entry source r u)
    {locate : String → ActId} {base : ActId}
    (eq : ∀ n, g (.binding (locate n) n) = .binding base n)
    {row now es a value} (pre : RowPrefix R r entry row now es)
    (next : row.attempt R = .access a value)
    (point : SourcePt) (tc : TypeCells T) (v : Valuation) (p : RPlace T) :
    ∃ src viewed, RowPrefix R u source src viewed (es.map (RowEvent.renamed g)) ∧
      u.storeBefore R point source (RowEvent.accesses es).length = some viewed ∧
      src.attempt R = .access (a.renamed g) (value.map (Held.renamed g)) ∧
      src.claimed R viewed = (row.claimed R now).map (Held.renamed g) ∧
      ∀ n actual, concretize tc v now (rootAct locate base p.root) (p.take n) = some actual →
        ∃ selected, concretize tc v viewed base (p.take n) = some selected ∧
          selected.capture [] = (actual.capture []).renamed g := by
  obtain ⟨src, viewed, past, atCut⟩ := pair.atPrefix pre
  have store := past.storeBefore (point := point)
  rw [RowEvent.accesses_renamed, List.length_map] at store
  exact ⟨src, viewed, past, store, atCut.attempt next, atCut.claimed, fun n actual hit =>
    MemberSelections.selectionAt atCut.seen pair.names pair.inj eq (p := p.take n) hit⟩

#print axioms selectionBefore

end Kernel.NamedRows
