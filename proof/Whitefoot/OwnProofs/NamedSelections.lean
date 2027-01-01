module

public import Whitefoot.MemberSelections

/-! # Selections under the root exchange of an ordered member

Only the root is looked up by name. Every further step uses the current
store, including descriptor reads and the order of a captured selection.
-/

@[expose] public section


namespace Kernel.MemberSelections

variable {T : Type} {g : Root → Root} {ok : Held → Prop} {s t : Store}

theorem place_inj (inj : ∀ a b, g a = g b → a = b) {p q : Place}
    (eq : p.renamed g = q.renamed g) : p = q := by
  cases p; cases q
  simp only [Place.renamed, Place.mk.injEq] at eq ⊢
  exact ⟨inj _ _ eq.1, eq.2⟩

theorem captureKeys (sel : Sel) (ks : List Place) :
    (renamed g sel).capture (ks.map (Place.renamed g)) = (sel.capture ks).renamed g := by
  cases sel <;> rfl

theorem places (sel : Sel) : (renamed g sel).places = sel.places.map (Place.renamed g) := by
  cases sel <;> rfl

theorem reach (sel : Sel) : (renamed g sel).reach = sel.reach.map (Place.renamed g) := by
  cases sel with
  | one => rfl
  | elems b es => cases b with | mk p k => cases k <;> simp [Sel.reach, renamed, Place.renamed, Place.below]

private theorem distinct (inj : ∀ a b, g a = g b → a = b) (xs : List Place) :
    (xs.map (Place.renamed g)).Nodup ↔ xs.Nodup := by
  induction xs with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons, List.nodup_cons, ih]
    have mem : x.renamed g ∈ xs.map (Place.renamed g) ↔ x ∈ xs := by
      constructor
      · intro h
        obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
        exact place_inj inj eq ▸ hy
      · exact fun h => List.mem_map.mpr ⟨_, h, rfl⟩
    rw [mem]

theorem entries (inj : ∀ a b, g a = g b → a = b) (p : Place) (code : Nat) :
    entriesAt (p.renamed g) code = (entriesAt p code).map (renamed g) := by
  unfold entriesAt
  cases Prelude.KeySet.capturedKeys code with
  | none => rfl
  | some keys =>
    have eq : keys.map (p.renamed g).entry = (keys.map p.entry).map (Place.renamed g) := by
      rw [List.map_map]; rfl
    simp only [eq, distinct inj]
    split <;> rfl

theorem desc (seen : NamedAs g ok s t) (p : Place) : descriptor t (p.renamed g) = descriptor s p := by
  simp only [descriptor, word seen]

theorem step (seen : NamedAs g ok s t) (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
    (tc : TypeCells T) (v : Valuation) (x : Sel) (a : StepR T) :
    selStep tc v t (renamed g x) a = (selStep tc v s x a).map (renamed g) := by
  cases x with
  | elems b es =>
    cases a with
    | index => exact index seen tc v _ _ _
    | range =>
      simp only [renamed, selStep]
      split
      · rfl
      · rw [Option.map_some, renamed, List.map_take, List.map_drop]
    | measure =>
      simp only [renamed, selStep, List.length_map]
      split <;> rfl
    | _ => rfl
  | one p =>
    cases a with
    | index => exact index seen tc v _ _ _
    | deref =>
      simp only [renamed, selStep, seen.get, frozenRoot names]
      cases s.get? p with
      | none => rfl
      | some h => cases h <;> cases p.root.isFrozen <;> rfl
    | content =>
      simp only [renamed, selStep, seen.get]
      cases s.get? p with
      | none => rfl
      | some h =>
        cases h with
        | owned v => cases v <;> first | rfl | simp [Held.renamed, renamed, Place.renamed, names.frozen]
        | _ => rfl
    | key | keys =>
      simp only [renamed, selStep, seen.get]
      cases s.get? p with
      | none => rfl
      | some h =>
        cases h with
        | owned o => cases o <;> first | rfl | exact entries inj _ _
        | _ => rfl
    | segment ty i =>
      simp only [renamed, selStep, seen.get, desc seen]
      cases s.get? p with
      | none => rfl
      | some h =>
        cases h with
        | owned o =>
          cases descriptor s p with
          | none => rfl
          | some d =>
            obtain ⟨n, head, cap⟩ := d
            simp only [Option.map_some, Held.renamed]
            cases tc.segmentExtent ty o (v i) with
            | none => rfl
            | some pair =>
              obtain ⟨lo, hi⟩ := pair
              simp only [Option.map_some, RowsAlong.slotPlaces_renamed]
              rfl
        | _ => rfl
    | range | page | part | segAll =>
      simp only [renamed, selStep, desc seen]
      cases descriptor s p with
      | none => rfl
      | some d =>
        obtain ⟨n, head, cap⟩ := d
        simp only [Option.map_some, RowsAlong.slotPlaces_renamed]
        rfl
    | _ => rfl

theorem shape (seen : NamedAs g ok s t) (tc : TypeCells T) (v : Valuation) (x : Sel) (a : StepR T) :
    (renamed g x).stepShaped tc v t a = x.stepShaped tc v s a := by
  cases x with
  | elems => cases a <;> rfl
  | one p =>
    cases a <;> first | rfl | simp only [renamed, Sel.stepShaped, Sel.lenShaped, desc seen, seen.get]
    cases s.get? p with
    | none => rfl
    | some h => cases h <;> rfl

theorem bound (seen : NamedAs g ok s t) (tc : TypeCells T) (v : Valuation) (x : Sel) (a : StepR T) :
    (renamed g x).stepBound tc v t a = x.stepBound tc v s a := by
  cases x <;> cases a <;> first | rfl | simp only [renamed, Sel.stepBound, Sel.len?, Sel.pageBound, word seen, List.length_map]

theorem formed (seen : NamedAs g ok s t) (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
    (tc : TypeCells T) (v : Valuation) (x : Sel) (a : StepR T) :
    formationStep tc v t (renamed g x) a = (formationStep tc v s x a).map (renamed g) := by
  rw [formationStep, formationStep, shape seen, bound seen]
  split
  · exact step seen names inj _ _ _ _
  · rfl

theorem walk {left right : Sel → StepR T → Option Sel}
    (along : ∀ x a, right (renamed g x) a = (left x a).map (renamed g))
    (steps : List (StepR T)) (start : Option Sel) :
    steps.foldl (fun acc a => acc.bind fun x => right x a) (start.map (renamed g)) =
    (steps.foldl (fun acc a => acc.bind fun x => left x a) start).map (renamed g) := by
  induction steps generalizing start with
  | nil => rfl
  | cons a rest ih =>
    cases start with
    | none => exact ih none
    | some x =>
      simp only [List.foldl_cons, Option.map_some, Option.bind_some, along]
      exact ih _

/-- The argument of rootSel is specific to the name, including the saved
entry binding of a reference parameter. -/
def rootAct (home : String → ActId) (base : ActId) : SRoot → ActId
  | .binding x | .state x => home x
  | .refParam x => home (entryName x)
  | .constant _ => base

theorem root (seen : NamedAs g ok s t) (names : RootMap g) {home : String → ActId} {base : ActId}
    (eq : ∀ n, g (.binding (home n) n) = .binding base n) (x : SRoot) :
    rootSel t base x = (rootSel s (rootAct home base x) x).map (renamed g) := by
  cases x with
  | binding n => simp [rootSel, rootAct, renamed, Place.binding, Place.renamed, eq]
  | constant c => simp [rootSel, renamed, Place.renamed, names.constant]
  | refParam n =>
    simp only [rootSel, rootAct, ← eq (entryName n), seen.root]
    cases s.root? (.binding (home (entryName n)) (entryName n)) with
    | none => rfl
    | some h => cases h <;> rfl
  | state n =>
    simp only [rootSel, rootAct, ← eq n, seen.root]
    cases s.root? (.binding (home n) n) with
    | none => rfl
    | some h =>
      cases h with
      | ref p ks =>
        obtain ⟨r, path⟩ := p
        cases r with
        | binding a x =>
          obtain ⟨_, fixed⟩ := names.binding a x
          simp [Held.renamed, Place.renamed, fixed]
        | _ => cases path <;> simp [Held.renamed, Place.renamed, names.state, names.word, names.frozen,
            names.constant, renamed]
      | _ => rfl

theorem path (seen : NamedAs g ok s t) (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
    {home : String → ActId} {base : ActId} (eq : ∀ n, g (.binding (home n) n) = .binding base n)
    (tc : TypeCells T) (v : Valuation) (p : RPlace T) :
    concretize tc v t base p =
      (concretize tc v s (rootAct home base p.root) p).map (renamed g) := by
  unfold concretize
  rw [root seen names eq]
  exact walk (step seen names inj tc v) _ _

theorem selectionAt (seen : NamedAs g ok s t) (names : RootMap g) (inj : ∀ a b, g a = g b → a = b)
    {home : String → ActId} {base : ActId} (eq : ∀ n, g (.binding (home n) n) = .binding base n)
    {tc : TypeCells T} {v : Valuation} {p : RPlace T} {actual : Sel}
    (hit : concretize tc v s (rootAct home base p.root) p = some actual) :
    ∃ viewed, concretize tc v t base p = some viewed ∧ viewed.capture [] = (actual.capture []).renamed g := by
  rw [path seen names inj eq, hit]
  exact ⟨_, rfl, capture _⟩

#print axioms selectionAt
#print axioms formed

end Kernel.MemberSelections

namespace Kernel

/-- The judgment keeps the actual frame and valuation while the source
reading supplies the store. The raw case uses m.store. -/
def AnswersIn {C P T : Type} [Code C P] [PointReading P] [DecidableEq T]
    (c : C) (env : Env) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool)
    (nodes : NodeMap P T) (val : Machine P → Frame P → Valuation)
    (m : Machine P) (viewed : Store) : Prop :=
  ∀ s st f k j, RunningFrame c env m s st f → nodes f.point = some (k, j) →
    ∀ v, KeyVals (val m f) v → ∀ q, pr k j q = true →
      q.answerHolds tc v viewed f.readAct = true

end Kernel
