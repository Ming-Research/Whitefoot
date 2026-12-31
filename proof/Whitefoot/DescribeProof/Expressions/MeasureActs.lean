module

public import Whitefoot.DescribeProof.Expressions.PlaceReads

/-!
# The acts that read a measure (part L8, #2200)

What the walk of a measure and its acts are, and what the last of them names:

- `measureActs_stored`, `measureActs_run`, `measureActs_held`: the acts of a constant, a
  stored measure or a page count, of the length of a run the base forms, and of the length of what a binding
  refers to.
- `withAtom_constant`, `withAtom_word`, `withAtom_count` and the like: the walks of the rows.
- `measure_names`: a measure of the value at the place found names what the store has.
- `length_names`: a length names the number of elements of the run its reference is of.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

section Measuring

variable {σ : StateSetting} {at_ : PlaceAt} {st : State σ} {name m : String} {act : Act σ}

/-- The act that reads a measure at a place uses the place. -/
theorem measuring_goes (measuring : at_.measuring name m = some act) :
    ∃ p, act.place? = some p ∧ p ∈ at_.paths := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.measuring, root, Option.some.injEq] at measuring
    subst measuring
    exact ⟨⟨.root r, at_.path⟩, rfl, by simp [PlaceAt.paths, root]⟩
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.measuring, root, through] at measuring
    | some ref =>
      simp only [PlaceAt.measuring, root, through, Option.map_some, Option.some.injEq] at measuring
      subst measuring
      exact ⟨⟨.through ref, at_.path⟩, rfl, by simp [PlaceAt.paths, through]⟩

/-- An act that reads a measure of a place whose root the acts know goes to that root. -/
theorem measuring_root (measuring : at_.measuring name m = some act) {r : String} (root : at_.root = some r) :
    act.place? = some ⟨.root r, at_.path⟩ := by
  simp only [PlaceAt.measuring, root, Option.some.injEq] at measuring
  subst measuring
  rfl

/-- A place whose measure the next act reads is in use. -/
theorem measuring_inUse (measuring : at_.measuring name m = some act) (formed : act.formedIn st = true)
    {later : List (Act σ)} : at_.InUse st (act :: later) := by
  obtain ⟨p, goes, mem⟩ := measuring_goes measuring
  refine ⟨fun _ r root => ?_, .inr ⟨act, List.mem_cons_self, p, mem, [], by rw [goes, List.append_nil]⟩,
    fun root ref through => ?_⟩
  · simp only [PlaceAt.measuring, root, Option.some.injEq] at measuring
    subst measuring
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have capture := formed.1.2
    unfold State.capturePath at capture
    rw [Bool.and_eq_true] at capture
    obtain ⟨_, type⟩ := Option.isSome_iff_exists.1 capture.1
    obtain ⟨ver, _, version, _⟩ := versionType_spec type
    rw [version]
    rfl
  · simp only [PlaceAt.measuring, root, through, Option.map_some, Option.some.injEq] at measuring
    subst measuring
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.2

/-- It gives no root a version. -/
theorem measuring_roots (laws : StateLaws σ) (well : st.WellFormed = true)
    (measuring : at_.measuring name m = some act) (formed : act.formedIn st = true) :
    (st.perform act).roots = st.roots := by
  refine (perform_quiet laws (wellFormed_iff.1 well) act formed ?_).1.roots
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.measuring, root, Option.some.injEq] at measuring
    subst measuring
    rfl
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.measuring, root, through] at measuring
    | some ref =>
      simp only [PlaceAt.measuring, root, through, Option.map_some, Option.some.injEq] at measuring
      subst measuring
      rfl

/-- What it names is a count. -/
theorem measuring_type (laws : StateLaws σ) (well : st.WellFormed = true)
    (measuring : at_.measuring name m = some act) (formed : act.formedIn st = true) :
    (st.perform act).tyOf ((st.perform act).canon name) = some (σ.int 64 false) := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.measuring, root, Option.some.injEq] at measuring
    subst measuring
    exact RootTypes.value_measureAt laws (wellFormed_iff.1 well) formed
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.measuring, root, through] at measuring
    | some ref =>
      simp only [PlaceAt.measuring, root, through, Option.map_some, Option.some.injEq] at measuring
      subst measuring
      exact RootTypes.value_measureThrough laws (wellFormed_iff.1 well) formed

/-- The type the path of a place leads to, from its root's version where the acts know the
root, and else from what the reference refers to. -/
def _root_.Kernel.PlaceAt.TypeAt (q : PlaceAt) (st : State σ) (ty : σ.Ty) : Prop :=
  (∀ r, q.root = some r → st.versionType r q.path = some ty) ∧
    (q.root = none → ∃ ref rty, q.through = some ref ∧ (st.tyOf (st.canon ref)).bind σ.referent = some rty ∧
      pathTy σ rty (q.path.canonical st.canon) = some ty)

theorem _root_.Kernel.PlaceAt.TypeAt.leads {ty : σ.Ty} (h : at_.TypeAt st ty) (none_ : at_.root = none) (ref : String)
    (rty : σ.Ty) (through : at_.through = some ref) (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) :
    pathTy σ rty (at_.path.canonical st.canon) = some ty := by
  obtain ⟨ref', rty', through', refers', leads⟩ := h.2 none_
  rw [through] at through'
  cases through'
  rw [refers] at refers'
  cases refers'
  exact leads

/-- The act that reads a measure is formed only where the place has a type. -/
theorem measuring_typeAt (measuring : at_.measuring name m = some act) (formed : act.formedIn st = true) :
    ∃ ty, at_.TypeAt st ty := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.measuring, root, Option.some.injEq] at measuring
    subst measuring
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have capture := formed.1.2
    unfold State.capturePath at capture
    rw [Bool.and_eq_true] at capture
    obtain ⟨ty, type⟩ := Option.isSome_iff_exists.1 capture.1
    refine ⟨ty, fun r' is => ?_, fun none_ => ?_⟩
    · rw [root] at is
      cases is
      exact type
    · rw [root] at none_
      cases none_
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.measuring, root, through] at measuring
    | some ref =>
      simp only [PlaceAt.measuring, root, through, Option.map_some, Option.some.injEq] at measuring
      subst measuring
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      obtain ⟨⟨ty, selection, found⟩, is⟩ := Option.isSome_iff_exists.1 formed.1.2
      obtain ⟨⟨rty, refers, leads⟩, _⟩ := refReads_parts is
      refine ⟨ty, fun r is => ?_, fun _ => ⟨ref, rty, through, refers, leads⟩⟩
      rw [root] at is
      cases is

/-- What the store has at a place whose measure is read is of the type its path leads to. -/
theorem measure_fits (laws : StateLaws σ) (measuring : at_.measuring name m = some act)
    (formed : act.formedIn st = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {p : Place}
    {u : Owned} (names : at_.Names st a v p) (reads : ReadsAt st a v at_ p u)
    (got : a.store.get? p = some (.owned u)) : ∃ ty, σ.typed u ty = true ∧ at_.TypeAt st ty := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.measuring, root, Option.some.injEq] at measuring
    subst measuring
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have capture := formed.1.2
    unfold State.capturePath at capture
    rw [Bool.and_eq_true] at capture
    obtain ⟨ty, type⟩ := Option.isSome_iff_exists.1 capture.1
    refine ⟨ty, ?_, fun r' is => ?_, fun none_ => ?_⟩
    · cases formal : st.formal? r with
      | none => exact own_fits laws covers formal (names.1 r root) type got
      | some d => exact (reads.root r root d formal).fits ty type
    · rw [root] at is
      cases is
      exact type
    · rw [root] at none_
      cases none_
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.measuring, root, through] at measuring
    | some ref =>
      simp only [PlaceAt.measuring, root, through, Option.map_some, Option.some.injEq] at measuring
      subst measuring
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      obtain ⟨⟨ty, selection, found⟩, is⟩ := Option.isSome_iff_exists.1 formed.1.2
      obtain ⟨⟨rty, refers, leads⟩, _⟩ := refReads_parts is
      obtain ⟨_, _, rty', _, refers', _, _, fits⟩ := reads.through root ref through
      rw [refers] at refers'
      cases refers'
      refine ⟨ty, fits ty leads, fun r is => ?_, fun _ => ⟨ref, rty, through, refers, leads⟩⟩
      rw [root] at is
      cases is

/-- The act that reads a measure at a place is taken and names what the row finds, where the
store has a value there with that measure. -/
theorem measure_names (laws : StateLaws σ)
    (sized : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
      σ.typed (.int 64 false z) (σ.int 64 false) = true)
    (well : st.WellFormed = true) (runs : RunsListed σ st) (measuring : at_.measuring name m = some act)
    (formed : act.formedIn st = true) {c : ArrivalAt σ} {out : SValuation → Prop} {p : Place} {h : Held} {how : MeasureRead}
    (selects : ∀ ty, at_.TypeAt st ty → MeasureSelects σ ty m how)
    (each : ∀ v, out v → CoversUnder σ st c v → at_.Is st c v p ∧
      (∀ u, c.store.get? p = some (.owned u) → ReadsAt st c v at_ p u) ∧ at_.Based st v ∧
        ∃ u, c.store.get? p = some (.owned u) ∧ ∀ ty, σ.typed u ty = true → MeasureSelects σ ty m how →
          σ.hasMeasure ty m = true ∧ ∃ z, σ.measure ty m u = some z ∧ h = .owned (.int 64 false z)) :
    ∃ last, ActsTaken σ st [act] c c out last ∧ ∀ w, last w →
      contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some h ∧
        TypeHolds (st.perform act) name h := by
  by_cases ex : ∃ v, out v ∧ CoversUnder σ st c v
  · obtain ⟨v0, holds0, covers0⟩ := ex
    obtain ⟨is0, reads0, _, u, got, says⟩ := each v0 holds0 covers0
    obtain ⟨ty, typed, type⟩ := measure_fits laws measuring formed covers0 is0.names (reads0 u got) got
    obtain ⟨measured, z, value, is⟩ := says ty typed (selects ty type)
    obtain ⟨last, taken, content⟩ := place_measured laws sized well runs measuring formed got typed measured value
      fun v holds covers =>
        let ⟨is_, reads, based, _⟩ := each v holds covers
        ⟨is_, reads u got, based, type.1, type.leads⟩
    obtain ⟨z', value', range⟩ := laws.measure_present ty m u typed measured
    rw [value] at value'
    cases value'
    rw [is]
    exact ⟨last, taken, fun w holds => ⟨content w holds, _, measuring_type laws well measuring formed,
      typedHeld_of_typed laws (sized z range)⟩⟩
  · obtain ⟨taken, named⟩ := named_after (st := st) (act := act) (name := name) (a := c) (prior := out) (h := h)
      fun v ⟨u, holds, before, _⟩ _ => absurd ⟨u, holds, before⟩ ex
    exact ⟨_, taken, named⟩

/-- The act that reads a length is taken and names what the row finds, where its reference
is of a run with that many elements. -/
theorem length_names (laws : StateLaws σ) (well : st.WellFormed = true) {ref : String}
    (formed : (Act.lengthOf name ref : Act σ).formedIn st = true) {c : ArrivalAt σ} {out : SValuation → Prop}
    {rb : RunBase} {es ks : List Place} {h : Held}
    (each : ∀ v, out v → CoversUnder σ st c v → referenceValid st c v ref = true ∧
      contentIn (evalAll σ v st) (st.canon ref) = some (.range rb es ks) ∧
        σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true ∧
          h = .owned (.int 64 false (Int.ofNat es.length))) :
    ∃ last, ActsTaken σ st [.lengthOf name ref] c c out last ∧ ∀ w, last w →
      contentIn (evalAll σ w (st.perform (.lengthOf name ref))) ((st.perform (.lengthOf name ref)).canon name) = some h ∧
        TypeHolds (st.perform (.lengthOf name ref)) name h := by
  by_cases ex : ∃ v, out v ∧ CoversUnder σ st c v
  · obtain ⟨v0, holds0, covers0⟩ := ex
    obtain ⟨_, _, counted, is⟩ := each v0 holds0 covers0
    obtain ⟨last, taken, content⟩ := length_named (prior := out) laws well formed counted fun v holds covers =>
      let ⟨valid, held, _⟩ := each v holds covers
      ⟨valid, held⟩
    rw [is]
    exact ⟨last, taken, fun w holds => ⟨content w holds, _, RootTypes.value_lengthOf laws (wellFormed_iff.1 well) formed,
      typedHeld_of_typed laws counted⟩⟩
  · obtain ⟨taken, named⟩ := named_after (st := st) (act := .lengthOf name ref) (name := name) (a := c) (prior := out)
      (h := h) fun v ⟨u, holds, before, _⟩ _ => absurd ⟨u, holds, before⟩ ex
    exact ⟨_, taken, named⟩

theorem lengthOf_roots (laws : StateLaws σ) (well : st.WellFormed = true) {ref : String}
    (formed : (Act.lengthOf name ref : Act σ).formedIn st = true) :
    (st.perform (.lengthOf name ref)).roots = st.roots :=
  (perform_quiet laws (wellFormed_iff.1 well) (.lengthOf name ref) formed rfl).1.roots

end Measuring

end FormsProof

namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

theorem TypedAfter.after {σ : StateSetting} {rd : ActReads σ} {st : State σ} {xs ys : List (Act σ)} {e : Tree} {x : String}
    (h : TypedAfter rd st (xs ++ ys) e x) : TypedAfter rd (st.applyAll xs) ys e x := by
  intro t is
  have node := h t is
  rw [State.applyAll_append] at node
  exact node

/-- Where a place exists below another, that one exists and holds a value of its own. -/
theorem exists_front {s : Store} {p : Place} {w : Path} (some_ : w ≠ [])
    (there : s.placeExists ⟨p.root, p.path ++ w⟩ = true) :
    ∃ u, s.get? p = some (.owned u) ∧ s.placeExists p = true := by
  obtain ⟨u, got⟩ := RowLastBinding.owned_prefix there p.path.length (by
    have := List.length_pos_iff.2 some_
    rw [List.length_append]
    omega)
  rw [List.take_left] at got
  have root : s.rootExists p.root = true := by
    unfold Store.placeExists at there
    rw [Bool.and_eq_true, Bool.and_eq_true] at there
    exact there.1.1
  exact ⟨u, got, (rel_placeExists_of_root root got).1⟩

/-! ## The trees -/

/-- A measured place is its base and one more step. -/
theorem measured_base {prm : RowParams} {source : Source} {ps : List Tree} {b : Tree} {how : MeasureRead}
    (h : measured? prm source (.node "place" ps) = some (b, how)) :
    ∃ bs e, b = .node "place" bs ∧ ps = bs ++ [e] := by
  obtain ⟨e, kids, _⟩ := KnownReferents.measure_base h
  have prod : b.prod = "place" := by
    unfold measured? at h
    obtain ⟨⟨base, l⟩, last, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
    cases eq
    unfold namedLast? at last
    split at last
    · split at last
      · cases last
        rfl
      · cases last
    · cases last
  cases b with
  | leaf t => exact absurd prod (by simp [Tree.prod])
  | node pr bs =>
    have prod : pr = "place" := prod
    exact ⟨bs, e, by rw [prod], kids⟩

/-- A place that ends in a range step holds no reference at its end. -/
theorem run_unheld {b : Tree} {run : RunBorrow} (borrow : runBorrow? b = some run) : referentHolder? b = none := by
  obtain ⟨last, step, _⟩ := run_borrow_parts borrow
  have no : isReferentStep run.step = false := by
    obtain ⟨o, tail, d, kids, ends⟩ := step
    unfold isReferentStep
    rw [kids]
  unfold referentHolder?
  refine ite_eq_right ?_
  cases kids : b.kids with
  | nil =>
    rw [kids] at last
    cases last
  | cons a more =>
    cases more with
    | nil => exact Bool.false_ne_true
    | cons a' more =>
      rw [kids, List.getLast?_cons_cons] at last
      show ¬ ((a' :: more).getLast?.any isReferentStep = true)
      rw [last]
      show ¬ (isReferentStep run.step = true)
      rw [no]
      decide

section Acts

variable {σ : StateSetting} {rd : ActReads σ} {name : String}

/-- The acts of an atom that is a measure are the measure's. -/
theorem atomActs_measured {ps : List Tree} {b : Tree} {how : MeasureRead} {fuel : Nat} {acts : List (Act σ)} {x : String}
    (measure : rd.measure (.node "place" ps) = some (b, how))
    (gives : atomActs rd name (fuel + 1) (.node "atom" [.node "place" ps]) = some (acts, x)) :
    name = x ∧ measureActs rd name fuel (.node "place" ps) b how = some acts := by
  have kids : (Tree.node "atom" [.node "place" ps]).kids = [.node "place" ps] := rfl
  have form : atomActs rd name (fuel + 1) (.node "atom" [.node "place" ps]) =
      (measureActs rd name fuel (.node "place" ps) b how).map fun as => (as, name) := by
    rw [atomActs, kids]
    split
    · grind
    · grind
    · grind
    · grind
    · rename_i p same
      simp only [List.cons.injEq, and_true] at same
      subst same
      rw [measure]
    · grind
  rw [form] at gives
  obtain ⟨as, made, is⟩ := Option.map_eq_some_iff.1 gives
  cases is
  exact ⟨rfl, made⟩

/-- The acts of a constant, a stored measure or a page count: those of the place the measure
is of, then one that reads the measure. -/
theorem measureActs_stored {p b : Tree} {how : MeasureRead}
    (stored : how ≠ .elements ∧ how ≠ .entries) {fuel : Nat} {acts : List (Act σ)}
    (gives : measureActs rd name fuel p b how = some acts) :
    ∃ fl t as at_ act, p.tokens.getLast? = some t ∧ placeActs rd name fl (how.owner b) = some (as, at_) ∧
      at_.measuring name (how.name t.text) = some act ∧ acts = as ++ [act] := by
  cases fuel with
  | zero =>
    unfold measureActs at gives
    cases gives
  | succ fuel =>
    have form : measureActs rd name (fuel + 1) p b how = p.tokens.getLast?.bind fun t =>
        (placeActs rd name fuel (how.owner b)).bind fun x =>
          (x.2.measuring name (how.name t.text)).map fun act => x.1 ++ [act] := by
      cases how with
      | elements => exact absurd rfl stored.1
      | entries => exact absurd rfl stored.2
      | _ =>
        unfold measureActs
        cases p.tokens.getLast? with
        | none => rfl
        | some t =>
          refine congrArg (Option.bind _) (funext fun x => ?_)
          obtain ⟨as, root, path, through, referent⟩ := x
          cases root with
          | some r => rfl
          | none =>
            cases through with
            | none => rfl
            | some ref => rfl
    rw [form] at gives
    obtain ⟨t, last, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain ⟨⟨as, at_⟩, found, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain ⟨act, measuring, is⟩ := Option.map_eq_some_iff.1 gives
    exact ⟨fuel, t, as, at_, act, last, found, measuring, is.symm⟩

/-- The length of a run the base forms: the run's acts, then one that reads its length. -/
theorem measureActs_run {p b : Tree} {how : MeasureRead} (length : how = .elements ∨ how = .entries) {run : RunBorrow}
    (borrow : runBorrow? b = some run) {fuel : Nat} {acts : List (Act σ)}
    (gives : measureActs rd name fuel p b how = some acts) :
    ∃ fl as made, runActs rd (name ++ " run") fl run (borrowOf b) = some (as, made) ∧
      acts = as ++ [.lengthOf name (name ++ " run")] := by
  cases fuel with
  | zero =>
    unfold measureActs at gives
    cases gives
  | succ fuel =>
    have form : measureActs rd name (fuel + 1) p b how = (runActs rd (name ++ " run") fuel run (borrowOf b)).map
        fun x => x.1 ++ [.lengthOf name (name ++ " run")] := by
      rcases length with rfl | rfl
      all_goals
        unfold measureActs
        rw [borrow] <;> rfl
    rw [form] at gives
    obtain ⟨⟨as, made⟩, ran, is⟩ := Option.map_eq_some_iff.1 gives
    exact ⟨fuel, as, made, ran, is.symm⟩

/-- The length of a run a selector names: the acts that form the reference to it, then one
that reads its length. -/
theorem measureActs_selected {p b : Tree} {how : MeasureRead} (length : how = .elements ∨ how = .entries)
    (borrow : runBorrow? b = none) {d : DescriptorBorrow} (selects : rd.descriptorFor b = some d) {fuel : Nat}
    {acts : List (Act σ)} (gives : measureActs rd name fuel p b how = some acts) :
    ∃ fl as x, atomActs rd (name ++ " run") fl (borrowAtom b) = some (as, x) ∧
      acts = as ++ [.lengthOf name (name ++ " run")] := by
  cases fuel with
  | zero =>
    unfold measureActs at gives
    cases gives
  | succ fuel =>
    have form : measureActs rd name (fuel + 1) p b how = (atomActs rd (name ++ " run") fuel (borrowAtom b)).map
        fun x => x.1 ++ [.lengthOf name (name ++ " run")] := by
      rcases length with rfl | rfl
      all_goals
        unfold measureActs
        rw [borrow]
        dsimp only
        rw [selects] <;> rfl
    rw [form] at gives
    obtain ⟨⟨as, x⟩, ran, is⟩ := Option.map_eq_some_iff.1 gives
    exact ⟨fuel, as, x, ran, is.symm⟩

/-- The length of what a reference refers to: the acts that give the reference, then one
that reads its length. -/
theorem measureActs_held {p b : Tree} {how : MeasureRead} (length : how = .elements ∨ how = .entries)
    (borrow : runBorrow? b = none) (other : rd.descriptorFor b = none) {fuel : Nat} {acts : List (Act σ)}
    (gives : measureActs rd name fuel p b how = some acts) :
    ∃ fl as at_ ref, placeActs rd name fl b = some (as, at_) ∧ at_.path = [] ∧ at_.through = some ref ∧
      acts = as ++ [.lengthOf name ref] := by
  cases fuel with
  | zero =>
    unfold measureActs at gives
    cases gives
  | succ fuel =>
    have form : measureActs rd name (fuel + 1) p b how = (placeActs rd name fuel b).bind fun x =>
        if x.2.path.isEmpty = true then x.2.through.map fun ref => x.1 ++ [.lengthOf name ref] else none := by
      rcases length with rfl | rfl
      all_goals
        unfold measureActs
        rw [borrow]
        dsimp only
        rw [other]
        cases placeActs rd name fuel b with
        | none => rfl
        | some x =>
          obtain ⟨as, root, path, through, referent⟩ := x
          cases path with
          | nil =>
            cases through with
            | none => rfl
            | some ref => rfl
          | cons step rest => rfl
    rw [form] at gives
    obtain ⟨⟨as, at_⟩, found, gives⟩ := Option.bind_eq_some_iff.1 gives
    dsimp only at gives
    split at gives
    · next empty =>
      obtain ⟨ref, through, is⟩ := Option.map_eq_some_iff.1 gives
      exact ⟨fuel, as, at_, ref, found, List.isEmpty_iff.1 empty, through, is.symm⟩
    · cases gives

/-- A place that a reference gives as a whole and that is no run is the referent of a
binding. -/
theorem held_base {b : Tree} {fuel : Nat} {as : List (Act σ)} {at_ : PlaceAt} {ref : String}
    (found : placeActs rd name fuel b = some (as, at_)) (empty : at_.path = []) (through : at_.through = some ref)
    (borrow : runBorrow? b = none) :
    ∃ x r t e, b.kids = [.node "pbase" [.leaf x], e] ∧ e.kids = [.leaf t] ∧ List.lookup x.text rd.names = some r ∧
      as = [.read (name ++ " reference") r []] ∧ name ++ " reference" = ref := by
  cases fuel with
  | zero =>
    unfold placeActs at found
    cases found
  | succ fuel =>
    obtain ⟨x, r, steps, kids, scope, cases_⟩ := place_cases found
    rcases cases_ with ⟨_, _, _, direct, _⟩ | ⟨t, e, rest, more, rfl, one, gives, rfl, _, goes, _⟩ |
      ⟨above, e, rest, run, front, made, more, rfl, _, _, borrows, _, gives, _⟩
    · rw [direct] at through
      cases through
    · rw [empty] at gives
      obtain ⟨rfl, rfl⟩ := steps_none gives
      rw [goes] at through
      exact ⟨x, r, t, e, kids, one, scope, rfl, Option.some.inj through⟩
    · rw [empty] at gives
      obtain ⟨rfl, _⟩ := steps_none gives
      have whole : b = .node b.prod ((.node "pbase" [.leaf x] :: above) ++ [e]) := by
        cases b with
        | leaf t => cases kids
        | node pr ks =>
          have kids : ks = _ := kids
          rw [kids] <;> rfl
      rw [← whole, borrow] at borrows
      cases borrows

end Acts

/-! ## The walks -/

section Walks

variable {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)} {fuel : Nat} {Q : Type}
  {ps : List Tree} {b : Tree}

theorem withAtom_constant {z : Nat} (measure : measured? prm source (.node "place" ps) = some (b, .constant z))
    (k : Held → Row Q) : withAtom prm source act names (fuel + 1) (.node "atom" [.node "place" ps]) k =
      withPlace prm source act names fuel b fun _ => k (.owned (.int 64 false z)) := by
  have kids : (Tree.node "atom" [.node "place" ps]).kids = [.node "place" ps] := rfl
  rw [withAtom, kids]
  split
  · grind
  · grind
  · grind
  · rename_i p same
    simp only [List.cons.injEq, and_true] at same
    subst same
    rw [measure]
  · grind

theorem withAtom_word {path : Path} (measure : measured? prm source (.node "place" ps) = some (b, .word path))
    (k : Held → Row Q) : withAtom prm source act names (fuel + 1) (.node "atom" [.node "place" ps]) k =
      withPlace prm source act names fuel b fun q => .read (q.below path).place k := by
  have kids : (Tree.node "atom" [.node "place" ps]).kids = [.node "place" ps] := rfl
  rw [withAtom, kids]
  split
  · grind
  · grind
  · grind
  · rename_i p same
    simp only [List.cons.injEq, and_true] at same
    subst same
    rw [measure]
  · grind

theorem withAtom_pages {path : Path} {size : Nat}
    (measure : measured? prm source (.node "place" ps) = some (b, .pages path size)) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) (.node "atom" [.node "place" ps]) k =
      match pagedOwner? b with
      | some owner => withPlace prm source act names fuel owner fun q => .read (q.below path).place (withPageCount size k)
      | none => .outside "a page count of a place that selects no pages" := by
  have kids : (Tree.node "atom" [.node "place" ps]).kids = [.node "place" ps] := rfl
  rw [withAtom, kids]
  split
  · grind
  · grind
  · grind
  · rename_i p same
    simp only [List.cons.injEq, and_true] at same
    subst same
    rw [measure] <;> rfl
  · grind

/-- A length's walk: of the run its base forms, of what its base's binding holds, or of the
reference to the run a selector names. -/
theorem withAtom_elements (measure : measured? prm source (.node "place" ps) = some (b, .elements))
    (k : Held → Row Q) : withAtom prm source act names (fuel + 1) (.node "atom" [.node "place" ps]) k =
      match runBorrow? b with
      | some run => withRunOf prm source act names fuel run (withCount k)
      | none =>
        match referentHolder? b with
        | some holder => withPlace prm source act names fuel holder fun q => .read q.place (withCount k)
        | none =>
          match descriptorBorrow? (prm.storage source) b with
          | some _ => withAtom prm source act names fuel (borrowAtom b) (withCount k)
          | none => .outside "a length of a place that is no run" := by
  have kids : (Tree.node "atom" [.node "place" ps]).kids = [.node "place" ps] := rfl
  rw [withAtom, kids]
  split
  · grind
  · grind
  · grind
  · rename_i p same
    simp only [List.cons.injEq, and_true] at same
    subst same
    rw [measure] <;> rfl
  · grind

theorem withAtom_entryCount (measure : measured? prm source (.node "place" ps) = some (b, .entries))
    (k : Held → Row Q) : withAtom prm source act names (fuel + 1) (.node "atom" [.node "place" ps]) k =
      match referentHolder? b with
      | some holder => withPlace prm source act names fuel holder fun q =>
          .read q.place (withEntriesLength fun p _ => .read p k)
      | none => .outside "a length of a place that selects no entries" := by
  have kids : (Tree.node "atom" [.node "place" ps]).kids = [.node "place" ps] := rfl
  rw [withAtom, kids]
  split
  · grind
  · grind
  · grind
  · rename_i p same
    simp only [List.cons.injEq, and_true] at same
    subst same
    rw [measure] <;> rfl
  · grind

/-- A binding's name is where the binding is, whatever the fuel, or the walk stops for want
of it. -/
theorem withPlace_bound {t : Tok} {r pr : String} (scope : List.lookup t.text names = some r) (fuel : Nat) :
    (withPlace prm source act names fuel (.node pr [.node "pbase" [.leaf t]]) : (KeyedPlace → Row Q) → Row Q) =
        (fun _ => .outside "a place nested deeper than its tokens") ∨
      (withPlace prm source act names fuel (.node pr [.node "pbase" [.leaf t]]) : (KeyedPlace → Row Q) → Row Q) =
        fun k => k { place := Place.binding act r } := by
  match fuel with
  | 0 => exact .inl (funext fun k => withPlace_zero _ k)
  | 1 => exact .inl (funext fun k => (withPlace_steps (steps := []) rfl scope 0 k).trans (by rw [withSteps]))
  | fuel + 2 => exact .inr (funext fun k => withPlace_name scope k)

end Walks

end DescribeProof
end Kernel
