module

public import Whitefoot.ReadBodies.Exprs

/-!
# Places of fields in the row and in its ownership node

One source place is read twice: `withPlace` walks it as the row executes, and
`ReadBodies.placeOf` gives the path its event holds. `Fields` takes the answers
both need at each field or payload step [GRAM-13]. From them the two walks
take the same path, at every length. The row makes no access on the way, and
neither does the resolution of the event's path.
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty : Type}

/-- The steps `steps` of the place `whole`, the first of them its step `n`,
are fields and payload fields. The row's tables and the types of the node give
each of them one index. -/
inductive Fields (prm : RowParams) (src : Source) (at_ : At Ty) (whole : Tree) :
    Nat → List Tree → List (StepR Ty) → Path → Prop where
  | nil {n : Nat} : Fields prm src at_ whole n [] [] []
  | field {n i : Nat} {s : Tree} {dot x : Tok} {t : Ty} {mode : BindMode} {rest : List Tree}
      {es : List (StepR Ty)} {path : Path}
      (shape : s.kids = [.leaf dot, .leaf x])
      (base : at_.types.place at_.pos (at_.source whole) n = some (t, mode))
      (node : at_.types.field t x.text = some i)
      (row : prm.step src s = some i)
      (root : prm.throughFrozen src s = false)
      (tail : Fields prm src at_ whole (n + 1) rest es path) :
      Fields prm src at_ whole n (s :: rest) (.field i :: es) (i :: path)
  | payload {n v i : Nat} {s : Tree} {dot tag dot' x : Tok} {t : Ty} {mode : BindMode} {rest : List Tree}
      {es : List (StepR Ty)} {path : Path}
      (shape : s.kids = [.leaf dot, .leaf tag, .leaf dot', .leaf x])
      (base : at_.types.place at_.pos (at_.source whole) n = some (t, mode))
      (node : at_.types.payload t tag.text x.text = some (v, i))
      (row : prm.step src s = some i)
      (tail : Fields prm src at_ whole (n + 1) rest es path) :
      Fields prm src at_ whole n (s :: rest) (.payload v i :: es) (i :: path)

variable {prm : RowParams} {src : Source} {at_ : At Ty} {whole : Tree} {n : Nat}
  {steps : List Tree} {es : List (StepR Ty)} {path : Path}

/-- The node's path, with what the reading has made unchanged. -/
theorem Fields.reads (h : Fields prm src at_ whole n steps es path) :
    ∀ (fuel : Nat) (p : RPlace Ty) (m : Made Ty), steps.length < fuel →
      stepsOf at_ fuel whole n p steps m = .ok (p.extend es, m) := by
  induction h with
  | nil =>
    intro fuel p m enough
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      rw [stepsOf]
      simp only [RPlace.extend, List.append_nil]
      rfl
  | @field _ i _ _ _ _ _ _ _ _ shape base node row root tail ih =>
    intro fuel p m enough
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      have next := ih fuel (p.extend [.field i]) m (Nat.lt_of_succ_lt_succ enough)
      rw [stepsOf]
      simp only [shape, At.placeTy, base, need, pure_bind, node]
      rw [next]
      simp only [RPlace.extend, List.append_assoc, List.singleton_append]
  | @payload _ v i _ _ _ _ _ _ _ _ _ _ shape base node row tail ih =>
    intro fuel p m enough
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      have next := ih fuel (p.extend [.payload v i]) m (Nat.lt_of_succ_lt_succ enough)
      rw [stepsOf]
      simp only [shape, At.placeTy, base, need, pure_bind, node]
      rw [next]
      simp only [RPlace.extend, List.append_assoc, List.singleton_append]

/-- The row goes on at the same indices. This is an equation of rows, so it
holds at a cut whether or not the rest of the row succeeds. -/
theorem Fields.walks {Q : Type} (h : Fields prm src at_ whole n steps es path)
    {act : ActId} {scope : List (String × String)} {k : KeyedPlace → Row Q} :
    ∀ (fuel : Nat) (p : KeyedPlace), steps.length < fuel →
      withSteps prm src act scope fuel p steps k = k (p.below path) := by
  induction h with
  | nil =>
    intro fuel p enough
    cases fuel with
    | zero => cases enough
    | succ fuel => simp only [withSteps, KeyedPlace.below, List.append_nil]
  | field shape base node row root tail ih =>
    intro fuel p enough
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      simp only [withSteps, shape, withField, root, row, Bool.false_eq_true, ↓reduceIte]
      rw [ih fuel _ (Nat.lt_of_succ_lt_succ enough)]
      simp only [KeyedPlace.below, List.append_assoc, List.singleton_append]
  | payload shape base node row tail ih =>
    intro fuel p enough
    cases fuel with
    | zero => cases enough
    | succ fuel =>
      simp only [withSteps, shape, row]
      rw [ih fuel _ (Nat.lt_of_succ_lt_succ enough)]
      simp only [KeyedPlace.below, List.append_assoc, List.singleton_append]

/-- Steps that are fields or payload fields. -/
def isPart : StepR Ty → Bool
  | .field _ | .payload .. => true
  | _ => false

theorem Fields.parts (h : Fields prm src at_ whole n steps es path) : ∀ e ∈ es, isPart e = true := by
  induction h with
  | nil => exact fun _ mem => (List.not_mem_nil mem).elim
  | field _ _ _ _ _ _ ih | payload _ _ _ _ _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · exact ih e mem

/-- The selection the node's path makes is the place the row reached. -/
theorem Fields.selects (h : Fields prm src at_ whole n steps es path)
    (tc : TypeCells Ty) (val : Valuation) (s : Store) (q : Place) :
    es.foldl (fun acc e => acc.bind fun sel => selStep tc val s sel e) (some (.one q)) =
      some (.one (q.below path)) := by
  induction h generalizing q with
  | nil => simp only [List.foldl_nil, Place.below, List.append_nil]
  | @field _ i _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact (ih (q.below [i])).trans (by simp only [Place.below, List.append_assoc, List.singleton_append])
  | @payload _ _ i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact (ih (q.below [i])).trans (by simp only [Place.below, List.append_assoc, List.singleton_append])

theorem Fields.noLength (h : Fields prm src at_ whole n steps es path)
    (tc : TypeCells Ty) (val : Valuation) (s : Store) (q : Place) :
    takesLength tc val s (some (.one q)) es = false := by
  induction h generalizing q with
  | nil => rfl
  | @field _ i _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih (q.below [i])
  | @payload _ _ i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih (q.below [i])

private theorem silentSteps {off : Sym → List (SAccess Ty)} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty}
    {p : RPlace Ty} {d : Nat} {written : List (StepR Ty)} (parts : ∀ e ∈ written, isPart e = true)
    (split : writtenSteps c p = (d, written)) :
    resolveWith off kw c st p =
      (match holderOf c p, p.root with
       | some r, _ => [⟨.read, [bindingLoc r], false, none, none⟩]
       | none, .state x => [⟨.read, [bindingLoc x], false, none, none⟩]
       | none, _ => []) := by
  unfold resolveWith
  simp only [split]
  refine (congrArg _ ?_).trans (List.append_nil _)
  rw [List.flatMap_eq_nil_iff]
  intro i _
  cases hit : written[i]? with
  | none => rfl
  | some e =>
    have part := parts e (List.mem_of_getElem? hit)
    cases e <;> first | rfl | cases part

/-- A place of fields below a binding or a constant is resolved by no read. -/
theorem Fields.silent (h : Fields prm src at_ whole n steps es path)
    {off : Sym → List (SAccess Ty)} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {r : SRoot}
    (root : ∀ x, r ≠ .state x) : resolveWith off kw c st ⟨r, es⟩ = [] := by
  have none_ : holderOf c ⟨r, es⟩ = none := by
    unfold holderOf
    cases es with
    | nil => cases r <;> rfl
    | cons e rest =>
      have part := h.parts e List.mem_cons_self
      cases e <;> first | (cases part; done) | (cases r <;> rfl)
  rw [silentSteps h.parts (d := 0) (by unfold writtenSteps; rw [none_])]
  rw [none_]
  cases r <;> first | rfl | exact absurd rfl (root _)

/-- Below a reference variable the one read is the variable's. -/
theorem Fields.through (h : Fields prm src at_ whole n steps es path)
    {off : Sym → List (SAccess Ty)} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {x : String}
    (ref : c.body.isRef x = true) :
    resolveWith off kw c st ⟨.binding x, .deref :: es⟩ = [⟨.read, [bindingLoc x], false, none, none⟩] := by
  have some_ : holderOf c ⟨.binding x, .deref :: es⟩ = some x := by
    simp only [holderOf, ref, ↓reduceIte]
  rw [silentSteps h.parts (d := 1) (by unfold writtenSteps; rw [some_])]
  rw [some_]

/-- The access at the end of a place of fields below a binding is the one
its event lists: a read, a consumption or a write, in the store before it. -/
theorem Fields.matched [DecidableEq Ty] (h : Fields prm src at_ whole n steps es path)
    (tc : TypeCells Ty) (val : Valuation) (entry now : Store) (act : ActId) (dests : List Place)
    (st : AState Ty) (r : String) (kind : AccessKind) :
    accessMatches tc val entry now act dests
      { kind, place := (Place.binding act r).below path }
      ⟨kind, resolve st ⟨.binding r, es⟩, false, some ⟨.binding r, es⟩, none⟩ = true := by
  have loc : resolve st ⟨.binding r, es⟩ = [.path ⟨.binding r, es⟩] := by
    unfold resolve
    cases es with
    | nil => rfl
    | cons e rest =>
      have part := h.parts e List.mem_cons_self
      cases e <;> first | rfl | cases part
  have conc : concretize tc val now act ⟨.binding r, es⟩ =
      some (.one ((Place.binding act r).below path)) := h.selects tc val now (Place.binding act r)
  have always : ∀ o : Option Sel, o.all (fun _ => true) = true := fun o => by cases o <;> rfl
  have bounded : Loc.boundedAt tc val now act (.path ⟨.binding r, es⟩) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · refine List.all_eq_true.mpr fun i _ => ?_
      dsimp only [Loc.known]
      cases hit : es[i]? with
      | none => rfl
      | some e =>
        have part := h.parts e (List.mem_of_getElem? hit)
        cases e <;> first | rfl | cases part
    · refine List.all_eq_true.mpr fun i _ => ?_
      dsimp only [Loc.known]
      cases hit : es[i]? with
      | none => rfl
      | some e =>
        have part := h.parts e (List.mem_of_getElem? hit)
        cases e <;> first | (cases part; done) | exact always _
  have stored : Loc.stored tc val now act (.path ⟨.binding r, es⟩) ((Place.binding act r).below path) = true := by
    unfold Loc.stored
    simp only [Loc.known, conc, rootSel, h.noLength, Option.map_some, Option.getD_some, Sel.places,
      List.any_cons, List.any_nil, Bool.or_false, Bool.not_false, Bool.and_true]
    simp [Place.covers]
  have reached : concretizesB tc val now act (.path ⟨.binding r, es⟩) ((Place.binding act r).below path) = true := by
    simp [concretizesB, conc, Sel.places]
  unfold accessMatches
  simp [loc, Loc.known, formationStore, reached, bounded, stored]

/-- A whole place of fields below a binding in scope: the event's path, and
the row at that path, from the same tree. -/
theorem Fields.place {Q : Type} {x : Tok} {r : String} {act : ActId} {scope : List (String × String)}
    {k : KeyedPlace → Row Q} {name : String} {fuel : Nat} {m : Made Ty}
    (h : Fields prm src at_ (.node name (.node "pbase" [.leaf x] :: steps)) 0 steps es path)
    (node : at_.scope.lookup x.text = some r) (row : scope.lookup x.text = some r)
    (enough : steps.length + 1 < fuel) :
    placeOf at_ fuel (.node name (.node "pbase" [.leaf x] :: steps)) m = .ok (⟨.binding r, es⟩, m) ∧
    withPlace prm src act scope fuel (.node name (.node "pbase" [.leaf x] :: steps)) k =
      k ⟨(Place.binding act r).below path, []⟩ := by
  cases fuel with
  | zero => cases enough
  | succ fuel =>
    have lt := Nat.lt_of_succ_lt_succ enough
    constructor
    · rw [placeOf]
      simp only [Tree.kids, node]
      rw [h.reads fuel _ m lt]
      rfl
    · rw [withPlace]
      simp only [Tree.kids, row]
      rw [h.walks fuel _ lt]
      rfl

#print axioms Fields.place
#print axioms Fields.matched
#print axioms Fields.silent
#print axioms Fields.through
#print axioms Fields.selects

end Kernel.ReadBodies
