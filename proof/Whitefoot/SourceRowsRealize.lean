module

public import Whitefoot.SourceRowsProof.Operands
public import Whitefoot.Realize
public import Whitefoot.Prelude.LinkedSource

/-!
# The rows of calls and self-tail transfers meet chapter 9's realization

`Realize.lean` says what the row at a call node or at a guaranteed self-tail
transfer does (`NodeRealized`), and which places and references its control
names (`CallControlRealized`). Here the construct table's rows (`Rows.lean`)
of a call of a function with no source body, of a self-tail transfer and of
the stages of a result list that hold a call are proved to meet both.

The premises are what other parts give: that the instance a call names
describes its callee's boundary (`DescribesCall`, `DescribesHost`), which
`hostTarget_describes` and `suppliedTarget_describes` give for the targets
`Prelude/LinkedSource.lean` makes; that the layout places the row at a node of
its kind; and that each reference argument, as the call evaluates it, selects
the places of one of the argument's paths (`SelectsPaths`), which is part L4's
resolution. Where the call's result goes to one of the caller's bindings the
call's node contributes no write, and a later store of the result is a node of
its own. The node of an in-place update contributes the write of its target,
and the call itself writes its result there [OP-12] (`targetUpdateRow`).

Every one of these calls binds its arguments and their entry targets through
`boundArgs`, a source function's among them, so one lemma (`bound_refArgs`)
gives the reference arguments of each.
-/

@[expose] public section


namespace Kernel

variable {P T K : Type}

/-! ## Why an argument's evaluation is not defined -/

/-- The reading of a literal's text fails for no reason chapter 9's judgments exclude. -/
theorem literalValue_error {t : Tok} {why : String} (h : literalValue t = .error why) : ¬ L6Stuck why := by
  unfold literalValue at h
  repeat' (first | split at h | (cases h <;> (unfold L6Stuck; decide)))

private theorem noName (x : String) : ¬ L6Stuck ("the name " ++ x ++ " is not in scope") := by
  intro h
  have other : ∀ y ∈ l6Reasons, y.toList.take 5 ≠ "the name ".toList.take 5 := by
    unfold l6Reasons
    decide
  refine other _ h ?_
  rw [String.append_assoc, String.toList_append, List.take_append_of_le_length (by decide)]

private theorem passArgs_error : ∀ (ps : List (String × PassMode)) (hs : List Held) (why : String),
    passArgs ps hs = .error why → ¬ L6Stuck why
  | [], [], _, h => by simp [passArgs] at h
  | [], _ :: _, _, h => by
    simp [passArgs] at h
    subst h
    unfold L6Stuck
    decide
  | _ :: _, [], _, h => by
    simp [passArgs] at h
    subst h
    unfold L6Stuck
    decide
  | (_, _) :: ps, _ :: hs, _, h => by
    rw [passArgs] at h
    split at h
    · rename_i e
      cases h
      exact passArgs_error ps hs _ e
    · split at h <;> cases h
      unfold L6Stuck
      decide

/-! ## The ends of a row that evaluates arguments -/

private abbrev Fine (ctl : Control P → Prop) (row : Row P) : Prop :=
  RowEnds ctl (fun why => ¬ L6Stuck why) row

section ends

variable {ctl : Control P → Prop} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat}

private theorem runBaseEnds {held : Bool} {p : KeyedPlace} {k : Held → Row P} (hk : ∀ h, Fine ctl (k h)) :
    Fine ctl (withRunBase held p k) := by
  cases held with
  | true => exact .read _ _ hk
  | false => exact hk _

private theorem runEnds {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (hk : ∀ h, Fine ctl (k h)) : Fine ctl (withRun sub? base lo hi k) := by
  simp only [withRun]
  repeat' first
    | exact .outside _ (by unfold L6Stuck; decide)
    | exact hk _
    | refine RowEnds.read _ _ fun _ => ?_
    | split

private theorem countEnds {k : Held → Row P} (hk : ∀ h, Fine ctl (k h)) (h : Held) : Fine ctl (withCount k h) := by
  simp only [withCount]
  split <;> first | exact hk _ | exact .outside _ (by unfold L6Stuck; decide)

private theorem entriesEnds {k : Place → List Place → Row P} (hk : ∀ q ks, Fine ctl (k q ks)) (h : Held) :
    Fine ctl (withEntriesLength k h) := by
  simp only [withEntriesLength]
  split <;> first | exact hk _ _ | exact .outside _ (by unfold L6Stuck; decide)

private theorem keyBytesEnds {ps : List Place} {k : Prelude.MapKey → Row P} (hk : ∀ key, Fine ctl (k key)) :
    Fine ctl (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons p ps ih =>
    refine .read _ _ fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih fun key => hk (b :: key)
      | none => exact .outside _ (by unfold L6Stuck; decide)
    | ref | range => exact .outside _ (by unfold L6Stuck; decide)

private theorem mapEntriesEnds {p q : KeyedPlace} {k : Held → Row P} (hk : ∀ h, Fine ctl (k h)) :
    Fine ctl (Row.mapEntries p.borrowed q.borrowed k) := by
  refine .read _ _ fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact hk _
    | none => exact .outside _ (by unfold L6Stuck; decide)
  | ref | range => exact .outside _ (by unfold L6Stuck; decide)

private theorem operandEnds (ctl : Control P → Prop) (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) :
    (∀ n (k : Held → Row P), (∀ h, Fine ctl (k h)) → Fine ctl (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row P), (∀ q, Fine ctl (k q)) → Fine ctl (withPlace prm src act scope fuel n k)) ∧
    (∀ p ss (k : KeyedPlace → Row P), (∀ q, Fine ctl (k q)) →
      Fine ctl (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P), (∀ h, Fine ctl (k h)) → Fine ctl (withRunOf prm src act scope fuel r k)) ∧
    (∀ h s ss (k : KeyedPlace → Row P), (∀ q, Fine ctl (k q)) →
      Fine ctl (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ h ss (k : KeyedPlace → Row P), (∀ q, Fine ctl (k q)) →
      Fine ctl (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;>
      exact .outside _ (by unfold L6Stuck; decide)
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k hk
      rw [withAtom]
      split
      · split
        · exact hk _
        · exact .outside _ (literalValue_error ‹_›)
      · split
        · split
          · exact .read _ _ hk
          · exact .outside _ (noName _)
        · exact place _ _ fun q => .consume q.place _ hk
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          cases entriesBorrow? (prm.key src) p with
          | some ends => exact place _ _ fun q => place _ _ fun s => mapEntriesEnds hk
          | none =>
            dsimp only
            split
            · split
              · exact place _ _ fun _ => .read _ _ (entriesEnds fun q ks => hk (.ref q ks))
              · exact .outside _ (by unfold L6Stuck; decide)
            · split
              · refine place _ _ fun q => ?_
                split
                · refine atom _ _ fun _ => ?_
                  unfold withDescriptor
                  repeat' first
                    | exact .outside _ (by unfold L6Stuck; decide)
                    | exact runEnds hk
                    | refine RowEnds.read _ _ fun _ => ?_
                    | split
                · unfold withDescriptor
                  repeat' first
                    | exact .outside _ (by unfold L6Stuck; decide)
                    | exact runEnds hk
                    | refine RowEnds.read _ _ fun _ => ?_
                    | split
              · exact place _ _ fun q => hk q.borrowed
        | some r => exact runOf _ _ hk
      · repeat' first
          | exact .outside _ (by unfold L6Stuck; decide)
          | exact place _ _ fun q => .read _ _ hk
          | exact place _ _ fun q => .read _ _ (countEnds hk)
          | exact place _ _ fun q => .read _ _ (entriesEnds fun _ _ => .read _ _ hk)
          | exact place _ _ fun _ => hk _
          | exact runOf _ _ (countEnds hk)
          | split
      · exact .outside _ (by unfold L6Stuck; decide)
    · intro n k hk
      rw [withPlace]
      split
      · split
        · exact steps _ _ _ hk
        · split
          · exact steps _ _ _ hk
          · exact .outside _ (noName _)
      · exact .outside _ (by unfold L6Stuck; decide)
    · intro p ss k hk
      cases ss with
      | nil => exact hk p
      | cons s rest =>
        simp only [withSteps, withField, withSlot]
        repeat' first
          | exact steps _ _ _ hk
          | exact range _ _ _ _ hk
          | exact element _ _ _ hk
          | exact .outside _ (by unfold L6Stuck; decide)
          | refine RowEnds.read _ _ fun _ => ?_
          | refine keyBytesEnds fun _ => ?_
          | refine atom _ _ fun _ => ?_
          | split
    · intro r k hk
      rw [withRunOf]
      exact place _ _ fun q => runBaseEnds fun base => atom _ _ fun lo => atom _ _ fun hi => runEnds hk
    · intro h s ss k hk
      rw [withRangeStep]
      split
      · exact atom _ _ fun lo => atom _ _ fun hi => runEnds fun run => element _ _ _ hk
      · exact .outside _ (by unfold L6Stuck; decide)
    · intro h ss k hk
      cases ss with
      | nil =>
        rw [withElement]
        exact .outside _ (by unfold L6Stuck; decide)
      | cons s rest =>
        rw [withElement]
        repeat' first
          | exact .outside _ (by unfold L6Stuck; decide)
          | exact steps _ _ _ hk
          | refine atom _ _ fun _ => ?_
          | split

/-- Atoms go on with one value for each. -/
private theorem atomsEach {ns : List Tree} {k : List Held → Row P}
    (hk : ∀ hs, hs.length = ns.length → Fine ctl (k hs)) : Fine ctl (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil => exact hk [] rfl
  | cons n ns ih =>
    rw [withAtoms]
    exact (operandEnds ctl prm src act scope fuel).1 _ _ fun h =>
      ih fun hs len => hk (h :: hs) (by rw [List.length_cons, List.length_cons, len])

private theorem atomsEnds {ns : List Tree} {k : List Held → Row P} (hk : ∀ hs, Fine ctl (k hs)) :
    Fine ctl (withAtoms prm src act scope fuel ns k) :=
  atomsEach fun hs _ => hk hs

/-- A row that evaluates atoms ends as what it goes on with does. -/
theorem withAtoms_ends {ns : List Tree} {k : List Held → Row P}
    (hk : ∀ hs, RowEnds ctl (fun why => ¬ L6Stuck why) (k hs)) :
    RowEnds ctl (fun why => ¬ L6Stuck why) (withAtoms prm src act scope fuel ns k) :=
  atomsEnds hk

/-- A row that evaluates a place ends as what it goes on with does. -/
theorem withPlace_ends {n : Tree} {k : KeyedPlace → Row P}
    (hk : ∀ q, RowEnds ctl (fun why => ¬ L6Stuck why) (k q)) :
    RowEnds ctl (fun why => ¬ L6Stuck why) (withPlace prm src act scope fuel n k) :=
  (operandEnds ctl prm src act scope fuel).2.1 n k hk

private theorem passedEnds {ps : List (String × PassMode)} {hs : List Held}
    {k : List (String × Held) → Row P} (hk : ∀ args, Fine ctl (k args)) :
    Fine ctl (withPassed ps hs k) := by
  unfold withPassed
  split
  · exact hk _
  · exact .outside _ (passArgs_error _ _ _ ‹_›)

private theorem takenEnds {place : Tree} {moves : Bool} {enter : Place → Held → Row P}
    (h : ∀ q v, Fine ctl (enter q v)) : Fine ctl (takeUpdated prm src act scope fuel place moves enter) := by
  unfold takeUpdated
  refine (operandEnds ctl prm src act scope fuel).2.1 _ _ fun q => ?_
  split
  · exact .consume _ _ (h q.place)
  · exact .read _ _ (h q.place)

end ends

/-! ## The values a row's arguments evaluate to -/

/-- The argument atoms `as` give the values `hs` where the row begins with
the store and events given: the evaluation, followed by nothing. -/
def ArgsGive (reach : StrandReach) (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) (as : List Tree) (store : Store) (acc : List RowEvent) (hs : List Held) : Prop :=
  ∃ (s : Store) (evs : List RowEvent),
    execRow reach (withAtoms prm src act scope fuel as fun hs => .finish (.goto hs)) store acc = .ok s evs (.goto hs)

/-- An in-place update that begins with the store and events given locates
the place `q` and gives the values `hs`, the place's own first. -/
def UpdateGives (reach : StrandReach) (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) (u : TargetUpdate) (store : Store) (acc : List RowEvent) (q : Place) (hs : List Held) : Prop :=
  ∃ (s : Store) (evs : List RowEvent),
    execRow reach (takeUpdated prm src act scope fuel u.place u.moves fun q v =>
        withAtoms prm src act scope fuel u.rest fun hs => .finish (.goto (q, v :: hs))) store acc =
      .ok s evs (.goto (q, hs))

/-- Each reference argument's value selects the places of one of the paths
the argument's path set holds [REF-1]. -/
def SelectsPaths (places : CodePath → List Place) (site : CallSite) (hs : List Held) : Prop :=
  ∀ (k : Nat) (paths : List CodePath) (h : Held), site.args[k]? = some (.ref paths) → hs[k]? = some h →
    ∃ x ∈ paths, h.targets = some (places x)

private theorem outside_not_ok {reach : StrandReach} {why : String} {s s' : Store} {acc evs : List RowEvent}
    {c : Control P} (h : execRow reach (.outside why) s acc = .ok s' evs c) : False := by
  have h' : (RowResult.stuck why : RowResult P) = .ok s' evs c := h
  cases h'

private theorem finish_ok {reach : StrandReach} {c c' : Control P} {s s' : Store} {acc evs : List RowEvent}
    (h : execRow reach (.finish c) s acc = .ok s' evs c') : c' = c := by
  have h' : (RowResult.ok s acc c : RowResult P) = .ok s' evs c' := h
  cases h'
  rfl

/-- A row that evaluates operands and goes on with `k`, beside the
evaluation alone: where the row ends, the evaluation gave the values `k` went
on with. -/
private def Hands {α : Type} (k : α → Row P) (row : Row P) (values : Row α) : Prop :=
  ∀ (reach : StrandReach) (s : Store) (acc : List RowEvent) (s' : Store) (evs : List RowEvent) (c : Control P),
    execRow reach row s acc = .ok s' evs c →
    ∃ (a : α) (s₁ : Store) (acc₁ : List RowEvent),
      execRow reach values s acc = .ok s₁ acc₁ (.goto a) ∧ execRow reach (k a) s₁ acc₁ = .ok s' evs c

private theorem hands_here {α : Type} (k : α → Row P) (a : α) : Hands k (k a) (.finish (.goto a)) := by
  intro _ s acc _ _ _ h
  exact ⟨a, s, acc, rfl, h⟩

private theorem hands {α : Type} (k : α → Row P) : OperandRelation (Hands k) where
  outside := by
    intro why reach s acc s' evs c hx
    exact (outside_not_ok hx).elim
  read := by
    intro p j l h reach s acc s' evs c hx
    rw [execRow] at hx
    split at hx
    · rename_i v ok got
      obtain ⟨hs, s₁, acc₁, gave, went⟩ := h v reach s _ s' evs c hx
      refine ⟨hs, s₁, acc₁, ?_, went⟩
      rw [execRow, ok, got]
      exact gave
    · cases hx
  consume := by
    intro p j l mark h reach s acc s' evs c hx
    rw [execRow] at hx
    split at hx
    · rename_i v t ok got put
      obtain ⟨hs, s₁, acc₁, gave, went⟩ := h v reach t _ s' evs c hx
      refine ⟨hs, s₁, acc₁, ?_, went⟩
      rw [execRow, ok, got, put]
      exact gave
    · cases hx

section values

variable {reach : StrandReach} {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
  {fuel : Nat} {as : List Tree} {s s' : Store} {acc evs : List RowEvent} {c : Control P}

private theorem atoms_give_exact {k : List Held → Row P}
    (hx : execRow reach (withAtoms prm src act scope fuel as k) s acc = .ok s' evs c) :
    ∃ (hs : List Held) (s₁ : Store) (acc₁ : List RowEvent),
      execRow reach (withAtoms prm src act scope fuel as fun vs => .finish (.goto vs)) s acc =
        .ok s₁ acc₁ (.goto hs) ∧ execRow reach (k hs) s₁ acc₁ = .ok s' evs c := by
  have both : Hands k (withAtoms prm src act scope fuel as k)
      (withAtoms prm src act scope fuel as fun hs => .finish (.goto hs)) :=
    (hands k).atoms prm src act scope fuel as k _ (hands_here k)
  exact both reach s acc s' evs c hx

private theorem atoms_give {k : List Held → Row P}
    (hx : execRow reach (withAtoms prm src act scope fuel as k) s acc = .ok s' evs c) :
    ∃ (hs : List Held) (s₁ : Store) (acc₁ : List RowEvent),
      ArgsGive reach prm src act scope fuel as s acc hs ∧ execRow reach (k hs) s₁ acc₁ = .ok s' evs c := by
  obtain ⟨hs, s₁, acc₁, gave, went⟩ := atoms_give_exact hx
  exact ⟨hs, s₁, acc₁, ⟨s₁, acc₁, gave⟩, went⟩

private theorem passed_give {ps : List (String × PassMode)} {k : List Held → List (String × Held) → Row P}
    (hx : execRow reach (withAtoms prm src act scope fuel as fun hs => withPassed ps hs (k hs)) s acc =
      .ok s' evs c) :
    ∃ (hs : List Held) (args : List (String × Held)) (s₁ : Store) (acc₁ : List RowEvent),
      execRow reach (withAtoms prm src act scope fuel as fun vs => .finish (.goto vs)) s acc =
        .ok s₁ acc₁ (.goto hs) ∧ passArgs ps hs = .ok args ∧
        execRow reach (k hs (boundArgs (referencesOf ps) args)) s₁ acc₁ = .ok s' evs c := by
  obtain ⟨hs, s₁, acc₁, gave, went⟩ := atoms_give_exact hx
  unfold withPassed at went
  split at went
  · rename_i args pass
    exact ⟨hs, args, s₁, acc₁, gave, pass, went⟩
  · exact (outside_not_ok went).elim

private theorem given_length {hs : List Held} (gave : ArgsGive reach prm src act scope fuel as s acc hs) :
    hs.length = as.length := by
  obtain ⟨_, _, h⟩ := gave
  have each : Fine (fun c : Control (List Held) => ∀ l, c = .goto l → l.length = as.length)
      (withAtoms prm src act scope fuel as fun hs => .finish (.goto hs)) :=
    atomsEach fun hs len => .finish _ fun l eq => by cases eq; exact len
  exact RowEnds.exec each h hs rfl

private theorem update_gives {u : TargetUpdate} {k : Place × List Held → Row P}
    (hx : execRow reach (takeUpdated prm src act scope fuel u.place u.moves fun q v =>
        withAtoms prm src act scope fuel u.rest fun hs => k (q, v :: hs)) s acc = .ok s' evs c) :
    ∃ (q : Place) (hs : List Held) (s₁ : Store) (acc₁ : List RowEvent),
      UpdateGives reach prm src act scope fuel u s acc q hs ∧ execRow reach (k (q, hs)) s₁ acc₁ = .ok s' evs c := by
  have rest : ∀ (q : Place) (v : Held),
      Hands k (withAtoms prm src act scope fuel u.rest fun hs => k (q, v :: hs))
        (withAtoms prm src act scope fuel u.rest fun hs => .finish (.goto (q, v :: hs))) := fun q v =>
    (hands k).atoms prm src act scope fuel u.rest _ _ fun hs => hands_here k (q, v :: hs)
  have both : Hands k
      (takeUpdated prm src act scope fuel u.place u.moves fun q v =>
        withAtoms prm src act scope fuel u.rest fun hs => k (q, v :: hs))
      (takeUpdated prm src act scope fuel u.place u.moves fun q v =>
        withAtoms prm src act scope fuel u.rest fun hs => .finish (.goto (q, v :: hs))) := by
    unfold takeUpdated
    refine ((hands k).operands prm src act scope fuel).2.1 _ _ _ fun q => ?_
    cases u.moves with
    | true =>
      simp only [↓reduceIte]
      exact (hands k).consume q.place true (rest q.place)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hands k).read q.place (rest q.place)
  obtain ⟨⟨q, hs⟩, s₁, acc₁, gave, went⟩ := both reach s acc s' evs c hx
  exact ⟨q, hs, s₁, acc₁, ⟨s₁, acc₁, gave⟩, went⟩

end values

/-! ## What the bindings of a call hold -/

/-- The parameters' bindings hold the arguments in order, and a parameter
passed a reference is not one that owns its argument. -/
private theorem passArgs_ok : ∀ (ps : List (String × PassMode)) (hs : List Held) (args : List (String × Held)),
    passArgs ps hs = .ok args →
      args.map (·.1) = ps.map (·.1) ∧ args.map (·.2) = hs ∧
        ∀ (k : Nat) (x : String) (m : PassMode) (h : Held), ps[k]? = some (x, m) → hs[k]? = some h →
          h.targets.isSome = true → m ≠ .owned ∧ h.base.isSome = (m == .rangeRef)
  | [], [], args, h => by
    simp [passArgs] at h
    subst h
    exact ⟨rfl, rfl, fun k x m h hk => by simp at hk⟩
  | [], _ :: _, _, h => by simp [passArgs] at h
  | _ :: _, [], _, h => by simp [passArgs] at h
  | (x, m) :: ps, v :: hs, args, h => by
    rw [passArgs] at h
    split at h
    · cases h
    · rename_i args' rest
      obtain ⟨names, values, modes⟩ := passArgs_ok ps hs args' rest
      have later : (v.targets.isSome = true → m ≠ .owned ∧ v.base.isSome = (m == .rangeRef)) →
          ∀ (k : Nat) (y : String) (m' : PassMode) (w : Held), ((x, m) :: ps)[k]? = some (y, m') →
            (v :: hs)[k]? = some w → w.targets.isSome = true → m' ≠ .owned ∧ w.base.isSome = (m' == .rangeRef) := by
        intro first k y m' w hk hw ht
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk hw
          rw [← hw, ← hk.2]
          exact first (hw.symm ▸ ht)
        | succ k =>
          simp only [List.getElem?_cons_succ] at hk hw
          exact modes k y m' w hk hw ht
      split at h <;> cases h
      · exact ⟨by simp [names], by simp [values], later fun ht => by cases ht⟩
      · exact ⟨by simp [names], by simp [values], later fun _ => ⟨by decide, rfl⟩⟩
      · exact ⟨by simp [names], by simp [values], later fun _ => ⟨by decide, rfl⟩⟩

/-- The executed target's mode at the argument's position, including
the leading old value when the construct row performs an update. -/
theorem passArgs_mode {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)}
    (pass : passArgs ps hs = .ok args) {k : Nat} {x : String} {m : PassMode} {v : Held}
    (param : ps[k]? = some (x, m)) (actual : hs[k]? = some v) (ref : v.targets.isSome = true) :
    v.base.isSome = (m == .rangeRef) :=
  ((passArgs_ok ps hs args pass).2.2 k x m v param actual ref).2

/-- Before any ownership comparison, the list passed to the target
identifies the formal of a reference, including an empty range. -/
theorem enterTarget_referenceAt {mk : SourcePt → List Passed → P} {target : CallTarget}
    {hs : List Held} {dest : Place} {resume : Option P} {reach : StrandReach}
    {s last : Store} {acc events : List RowEvent} {ctl : Control P} {b : Boundary T K}
    (params : target.params = b.params.map fun p => (p.name, p.mode))
    (ran : execRow reach (enterTarget mk target hs dest resume) s acc = .ok last events ctl)
    {k : Nat} {u : Held} (hit : hs[k]? = some u) (ref : u.targets.isSome = true) :
    ∃ p, b.params[k]? = some p ∧ p.mode ≠ .owned ∧ u.base.isSome = (p.mode == .rangeRef) := by
  unfold enterTarget withPassed at ran
  split at ran
  · rename_i args pass
    obtain ⟨names, values, modes⟩ := passArgs_ok _ _ _ pass
    have len : hs.length = b.params.length := by
      rw [← values, List.length_map]
      rw [params] at names
      simpa only [List.length_map] using congrArg List.length names
    have small : k < b.params.length := by
      rw [← len]
      exact (List.getElem?_eq_some_iff.mp hit).1
    have at_ : b.params[k]? = some b.params[k] := List.getElem?_eq_getElem small
    refine ⟨_, at_, modes k b.params[k].name b.params[k].mode u ?_ hit ref⟩
    rw [params, List.getElem?_map, at_]
    rfl
  · exact (outside_not_ok ran).elim

/-- What a call binds (`boundArgs`) holds the reference arguments its site
resolves, each at its parameter and once more at the parameter's entry
target, where `refs` names each parameter passed one. -/
private theorem bound_refArgs {prog : Prog T K} {places : CodePath → List Place} {site : CallSite}
    {callee : Fn T K} {refs : List String} {hs : List Held} {args : List (String × Held)}
    (known : prog.fn? site.callee = some callee)
    (names : args.map (·.1) = callee.boundary.params.map (·.name)) (values : args.map (·.2) = hs)
    (arity : site.args.length = args.length) (sel : SelectsPaths places site hs)
    (refer : ∀ (k : Nat) (paths : List CodePath) (p : BoundaryParam T) (h : Held), site.args[k]? = some (.ref paths) →
      callee.boundary.params[k]? = some p → hs[k]? = some h → h.targets.isSome = true → p.name ∈ refs) :
    RefArgsRealized prog places site (boundArgs refs args) := by
  unfold boundArgs
  refine ⟨by rw [arity, List.length_append]; exact Nat.le_add_right _ _, ?_⟩
  intro k paths h ref got
  have small : k < args.length := arity ▸ (List.getElem?_eq_some_iff.mp ref).1
  have at_ : hs[k]? = some h := by
    rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact small), values] at got
    exact got
  obtain ⟨x, mem, selects⟩ := sel k paths h ref at_
  refine ⟨⟨x, mem, selects⟩, ?_⟩
  intro g p hg hp
  rw [known] at hg
  cases hg
  have name : args[k]?.map (·.1) = some p.name := by
    rw [← List.getElem?_map, names, List.getElem?_map, hp]
    rfl
  have value : args[k]?.map (·.2) = some h := by rw [← List.getElem?_map, values, at_]
  obtain ⟨a, found, eq⟩ := Option.map_eq_some_iff.mp name
  have first : a.1 = p.name := eq
  rw [found] at value
  have second : a.2 = h := Option.some.inj value
  have named := refer k paths p h ref hp at_ (by rw [selects]; rfl)
  refine List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_of_getElem? found, ?_⟩, ?_⟩)
  · exact List.contains_iff_mem.mpr (by rw [first]; exact named)
  · simp only [first, second]

/-- What a call passes by `passArgs` holds its reference arguments. -/
private theorem passed_refArgs {prog : Prog T K} {places : CodePath → List Place} {site : CallSite}
    {callee : Fn T K} {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)}
    (known : prog.fn? site.callee = some callee)
    (params : ps = callee.boundary.params.map fun p => (p.name, p.mode)) (arity : site.args.length = ps.length)
    (pass : passArgs ps hs = .ok args) (sel : SelectsPaths places site hs) :
    RefArgsRealized prog places site (boundArgs (referencesOf ps) args) := by
  obtain ⟨names, values, modes⟩ := passArgs_ok ps hs args pass
  have len : args.length = ps.length := by simpa using congrArg List.length names
  refine bound_refArgs known (by rw [names, params, List.map_map]; rfl) values (by rw [arity, len]) sel ?_
  intro k paths p h _ hp at_ ht
  have param : ps[k]? = some (p.name, p.mode) := by
    rw [params, List.getElem?_map, hp]
    rfl
  show p.name ∈ (ps.filter (·.2 != .owned)).map (·.1)
  exact List.mem_map.mpr ⟨(p.name, p.mode),
    List.mem_filter.mpr ⟨List.mem_of_getElem? param, bne_iff_ne.mpr (modes k _ _ h param at_ ht).1⟩, rfl⟩

/-- The binding of a parameter holds the argument at its ordinal. -/
private theorem passed_lookup (rest : List (String × Held)) (x : String) :
    ∀ (params : List (BoundaryParam T)) (args : List (String × Held)) (i : Nat) (h : Held),
      args.map (·.1) = params.map (·.name) → params.findIdx? (·.name == x) = some i →
      (args.map (·.2))[i]? = some h → (args ++ rest).lookup x = some h
  | [], _, i, h, _, hi, _ => by simp at hi
  | _ :: _, [], _, _, names, _, _ => by simp at names
  | p :: params, (y, v) :: args, i, h, names, hi, got => by
    simp only [List.map_cons, List.cons.injEq] at names
    obtain ⟨name, names⟩ := names
    subst name
    rw [List.findIdx?_cons] at hi
    by_cases e : p.name = x
    · have eq : (p.name == x) = true := beq_iff_eq.mpr e
      have eq' : (x == p.name) = true := beq_iff_eq.mpr e.symm
      simp only [eq, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at got
      subst got
      simp [List.lookup, eq']
    · have ne : (p.name == x) = false := beq_eq_false_iff_ne.mpr e
      have ne' : (x == p.name) = false := beq_eq_false_iff_ne.mpr fun h => e h.symm
      simp only [ne, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      simp only [List.map_cons, List.getElem?_cons_succ] at got
      have found := passed_lookup rest x params args j h names hj got
      simpa [List.lookup, ne'] using found

/-! ## Instances and boundaries -/

/-- The instance a call names describes the boundary of the call's callee:
its parameters in order with their modes, and whether it waits; and the site
gives one argument for each. -/
structure DescribesCall (t : CallTarget) (callee : Fn T K) (site : CallSite) : Prop where
  params : t.params = callee.boundary.params.map fun p => (p.name, p.mode)
  waits : t.waits = callee.boundary.waits
  arity : site.args.length = t.params.length

/-- The dynamic lookup uses the selected instance. Argument paths, selectors
and the start flag are still those of the formal call. -/
def CallTarget.executionSite (t : CallTarget) (site : CallSite) : CallSite :=
  { site with callee := t.name }

theorem CallTarget.executionSite_direct {t : CallTarget} {site : CallSite}
    (same : t.name = site.callee) : t.executionSite site = site := by
  unfold executionSite
  rw [same]

/-- Compare the complete list, including saved copies, against the ordered
values of this evaluation, before the callee's bindings are installed. -/
def CallTarget.bindsValues (t : CallTarget) (values : List Held) (passed : List (String × Held)) : Bool :=
  match passArgs t.params values with
  | .error _ => false
  | .ok xs => decide (passed = boundArgs t.referenceParams xs)

theorem CallTarget.bindsValues_iff {t : CallTarget} {values : List Held} {passed : List (String × Held)} :
    t.bindsValues values passed = true ↔
      ∃ xs, passArgs t.params values = .ok xs ∧ passed = boundArgs t.referenceParams xs := by
  unfold bindsValues
  cases passArgs t.params values <;> simp

/-- The argument values are the ordinary prefix of the installed bindings.
The saved copies cannot supply an operand at a missing ordinal. -/
theorem CallTarget.values_of_pass {t : CallTarget} {values : List Held} {xs : List (String × Held)}
    (pass : passArgs t.params values = .ok xs) :
    ((boundArgs t.referenceParams xs).take t.params.length).map Prod.snd = values := by
  obtain ⟨names, vals, _⟩ := passArgs_ok _ _ _ pass
  have len : xs.length = t.params.length := by simpa using congrArg List.length names
  unfold boundArgs
  rw [← len, List.take_left]
  exact vals

/-- Resolve paths at the formal site and take each saved name at the
same ordinal in the actual declaration. The lookup must succeed. -/
theorem CallTarget.references {t : CallTarget} {site : CallSite} {prog : Prog T K}
    {places : CodePath → List Place} {actual : Fn T K} {values : List Held} {passed : List (String × Held)}
    (known : prog.fn? t.name = some actual) (call : DescribesCall t actual site)
    (selected : SelectsPaths places site values) (bound : t.bindsValues values passed = true) :
    RefArgsRealized prog places (t.executionSite site) passed := by
  obtain ⟨xs, pass, rfl⟩ := bindsValues_iff.mp bound
  exact passed_refArgs (site := t.executionSite site) known call.params call.arity pass selected

/-- The instance a host call names describes the host function [HOST-2,
HOST-3]: its name; the parameters it may write, each named whole by a write
entry of its row, and each passed a reference with one path; and that only a
waiting call ends the execution. -/
structure DescribesHost (callee : Fn T K) (site : CallSite) (fn : HostFn) (writes : List String) (ends : Bool) :
    Prop where
  name : fn = callee.name
  waits : ends = true → callee.boundary.waits = true
  writes : writes = (callee.boundary.row.filter (·.cat == .writes)).map (·.root)
  whole : ∀ e ∈ callee.boundary.row, (e.cat == .writes) = true → e.steps = [] ∧
    ∃ (i : Nat) (p : CodePath), callee.boundary.params.findIdx? (·.name == e.root) = some i ∧
      site.args[i]? = some (.ref [p])

/-- The target linking gives a host call describes its function. -/
theorem Prelude.hostTarget_describes {tc : TypeCells Ty} {fn : Fn Ty RelClause} {ends : Bool} {site : CallSite}
    (arity : site.args.length = fn.boundary.params.length) (waits : ends = true → fn.boundary.waits = true)
    (whole : ∀ e ∈ fn.boundary.row, (e.cat == .writes) = true → e.steps = [] ∧
      ∃ (i : Nat) (p : CodePath), fn.boundary.params.findIdx? (·.name == e.root) = some i ∧
        site.args[i]? = some (.ref [p])) :
    DescribesCall (Prelude.hostTarget tc fn ends) fn site ∧
      ∃ writes, (Prelude.hostTarget tc fn ends).kind = .host fn.name writes ends ∧
        DescribesHost fn site fn.name writes ends :=
  ⟨⟨rfl, rfl, by rw [arity]; exact (List.length_map _).symm⟩, _, rfl, ⟨rfl, waits, rfl, whole⟩⟩

/-- The target linking gives a call of a supplied function describes the
instance it enters. -/
theorem Prelude.suppliedTarget_describes {tc : TypeCells Ty} {app : Prelude.Application} {i : Nat}
    {fn : Fn Ty RelClause} {site : CallSite} (arity : site.args.length = fn.boundary.params.length) :
    DescribesCall (Prelude.suppliedTarget tc app i fn) fn site ∧
      (Prelude.suppliedTarget tc app i fn).kind = .supplied (Prelude.suppliedPt i) ∧
      (Prelude.suppliedTarget tc app i fn).release = resultListWalk tc fn.boundary.results :=
  ⟨⟨rfl, rfl, by rw [arity]; exact (List.length_map _).symm⟩, rfl, rfl⟩

/-! ## How the rows end -/

section rows

variable {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {info : PosLookup} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {t : CallTarget} {as : List Tree} {dest : Place} {next : P}
  {r : Realization T P} {prog : Prog T K} {callee : Fn T K} {site : CallSite}

private theorem ordered_pass {ps : List (String × PassMode)} {hs : List Held}
    {args : List (String × Held)} (pass : passArgs ps hs = .ok args) :
    hs.length = ps.length ∧ args = (ps.map Prod.fst).zip hs := by
  obtain ⟨names, values, _⟩ := passArgs_ok _ _ _ pass
  have len := congrArg List.length names
  rw [← values, ← names]
  constructor
  · simpa only [List.length_map] using len
  · clear pass names values len
    induction args with
    | nil => rfl
    | cons pair rest ih =>
      obtain ⟨x, h⟩ := pair
      simp only [List.map_cons, List.zip_cons_cons, ← ih]

section
variable {reach : StrandReach} {s u : Store} {acc events : List RowEvent} {ctl : Control P}

/-- The evaluated operands and the caller's row finish at the same
store and event cut. Names come from the selected target. -/
theorem targetRow_arguments {entry : SourcePt} (kind : t.kind = .supplied entry)
    (ran : execRow reach (targetRow mk prm src act scope fuel t as dest (some next)) s acc =
      .ok u events ctl) :
    ∃ hs : List Held, hs.length = t.params.length ∧
      execRow reach (withAtoms prm src act scope fuel as fun vs => .finish (.goto vs)) s acc =
        .ok u events (.goto hs) ∧
      passArgs t.params hs = .ok ((t.params.map Prod.fst).zip hs) ∧
      ctl = .call (mk entry []) (boundArgs t.referenceParams ((t.params.map Prod.fst).zip hs)) [dest] next := by
  unfold targetRow enterTarget at ran
  obtain ⟨hs, args, s₁, acc₁, evaluated, pass, went⟩ := passed_give ran
  obtain ⟨count, rfl⟩ := ordered_pass pass
  simp only [kind, execRow] at went
  cases went
  exact ⟨hs, count, evaluated, pass, rfl⟩

/-- A start also passed the value-only check. Keep its actual result
destination and release walk on the very same control. -/
theorem startTargetRow_arguments {entry : SourcePt} {dest : Option Place} (kind : t.kind = .supplied entry)
    (ran : execRow reach (startTargetRow mk prm src act scope fuel t as dest (some next)) s acc =
      .ok u events ctl) :
    ∃ hs : List Held, hs.length = t.params.length ∧
      execRow reach (withAtoms prm src act scope fuel as fun vs => .finish (.goto vs)) s acc =
        .ok u events (.goto hs) ∧
      passArgs t.params hs = .ok ((t.params.map Prod.fst).zip hs) ∧
      (ownedAll ((boundArgs t.referenceParams ((t.params.map Prod.fst).zip hs)).map Prod.snd)).isSome = true ∧
      ctl = .start (mk entry []) (boundArgs t.referenceParams ((t.params.map Prod.fst).zip hs))
        dest next (if dest.isNone then some t.release else none) := by
  unfold startTargetRow at ran
  obtain ⟨hs, args, s₁, acc₁, evaluated, pass, went⟩ := passed_give ran
  obtain ⟨count, rfl⟩ := ordered_pass pass
  try dsimp only at went
  split at went
  · exact (outside_not_ok went).elim
  · rename_i values owned
    simp only [kind, execRow] at went
    cases went
    exact ⟨hs, count, evaluated, pass, Option.isSome_iff_exists.mpr ⟨values, owned⟩, rfl⟩

end

private theorem enterTarget_supplied {entry : SourcePt} {hs : List Held} (kind : t.kind = .supplied entry)
    (enters : r.entry site.callee = some (mk entry [])) (plain : site.starts = false)
    (one : callee.boundary.results.length = 1) :
    RowEnds (sourceCallEnds r callee site) (fun why => ¬ L6Stuck why) (enterTarget mk t hs dest (some next)) := by
  unfold enterTarget
  refine passedEnds fun args => ?_
  simp only [kind]
  exact .finish _ ⟨mk entry [], args, enters, Or.inl ⟨plain, [dest], next, rfl, one.symm⟩⟩

private theorem enterTarget_host {fn : HostFn} {writes : List String} {ends : Bool} {hs : List Held}
    (kind : t.kind = .host fn writes ends) (call : DescribesCall t callee site)
    (host : DescribesHost callee site fn writes ends) :
    RowEnds (hostCallEnds callee) (fun why => ¬ L6Stuck why) (enterTarget mk t hs dest (some next)) := by
  unfold enterTarget
  refine passedEnds fun args => ?_
  simp only [kind]
  split
  · rename_i over
    split
    · rw [host.name]
      exact .finish _ (Or.inr ⟨host.waits over, _, _, _, rfl⟩)
    · exact .outside _ (by unfold L6Stuck; decide)
  · rw [host.name, call.waits]
    exact .finish _ (Or.inl ⟨_, _, _, _, rfl⟩)

/-- A call of a supplied function enters the callee with one destination for
its one result. -/
theorem targetRow_supplied {entry : SourcePt} (kind : t.kind = .supplied entry)
    (enters : r.entry site.callee = some (mk entry [])) (plain : site.starts = false)
    (one : callee.boundary.results.length = 1) :
    RowEnds (sourceCallEnds r callee site) (fun why => ¬ L6Stuck why)
      (targetRow mk prm src act scope fuel t as dest (some next)) :=
  atomsEnds fun _ => enterTarget_supplied kind enters plain one

/-- An in-place update by a supplied function ends as its call does. -/
theorem targetUpdateRow_supplied {u : TargetUpdate} {entry : SourcePt} (kind : u.target.kind = .supplied entry)
    (enters : r.entry site.callee = some (mk entry [])) (plain : site.starts = false)
    (one : callee.boundary.results.length = 1) :
    RowEnds (sourceCallEnds r callee site) (fun why => ¬ L6Stuck why)
      (targetUpdateRow mk prm src act scope fuel u (some next)) :=
  takenEnds fun _ _ => atomsEnds fun _ => enterTarget_supplied kind enters plain one

/-- A starting call of a supplied function starts a context at the callee: one
with a destination is of a callee with one result, and a whole statement's
start carries the release its result types derive. -/
theorem startTargetRow_supplied {entry : SourcePt} {dest : Option Place} (kind : t.kind = .supplied entry)
    (enters : r.entry site.callee = some (mk entry [])) (starts : site.starts = true)
    (one : dest.isSome = true → callee.boundary.results.length = 1)
    (release : t.release = resultListWalk (r.states site.callee 0).tc callee.boundary.results) :
    RowEnds (sourceCallEnds r callee site) (fun why => ¬ L6Stuck why)
      (startTargetRow mk prm src act scope fuel t as dest (some next)) := by
  unfold startTargetRow
  refine atomsEnds fun hs => passedEnds fun args => ?_
  try dsimp only
  split
  · exact .outside _ (by unfold L6Stuck; decide)
  · simp only [kind]
    exact .finish _ ⟨mk entry [], args, enters, Or.inr ⟨starts, dest, next, _, rfl, one, by rw [release]⟩⟩

/-- A host call ends in a call of the host function its callee is, or in the
end of the execution by one. -/
theorem targetRow_host {fn : HostFn} {writes : List String} {ends : Bool} (kind : t.kind = .host fn writes ends)
    (call : DescribesCall t callee site) (host : DescribesHost callee site fn writes ends) :
    RowEnds (hostCallEnds callee) (fun why => ¬ L6Stuck why)
      (targetRow mk prm src act scope fuel t as dest (some next)) :=
  atomsEnds fun _ => enterTarget_host kind call host

/-- An in-place update by a host function ends as its call does. -/
theorem targetUpdateRow_host {u : TargetUpdate} {fn : HostFn} {writes : List String} {ends : Bool}
    (kind : u.target.kind = .host fn writes ends) (call : DescribesCall u.target callee site)
    (host : DescribesHost callee site fn writes ends) :
    RowEnds (hostCallEnds callee) (fun why => ¬ L6Stuck why)
      (targetUpdateRow mk prm src act scope fuel u (some next)) :=
  takenEnds fun _ _ => atomsEnds fun _ => enterTarget_host kind call host

/-- A self-tail transfer goes to the entry of its own function. -/
theorem tailRow_ends {pt : SourcePt} {f : SourceFn} {name : String}
    (enters : r.entry name = some (mk (entryWith f).1 (entryWith f).2)) :
    RowEnds (fun ctl => ∃ (e : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
        ctl = .tail e args rel ∧ r.entry name = some e) (fun why => ¬ L6Stuck why)
      (tailRow mk prm src info pt act scope fuel f as) := by
  unfold tailRow
  exact atomsEnds fun _ => passedEnds fun args => .finish _ ⟨_, args, _, rfl, enters⟩

/-- A call of a source function enters the callee with one destination for
its one result. -/
theorem callRow_ends {g : SourceFn} {named : List (String × Tree)}
    (enters : r.entry site.callee = some (mk (entryWith g).1 (entryWith g).2)) (plain : site.starts = false)
    (one : callee.boundary.results.length = 1) :
    RowEnds (sourceCallEnds r callee site) (fun why => ¬ L6Stuck why)
      (callRow mk prm src act scope fuel g named [dest] (some next)) := by
  unfold callRow withArgs
  refine atomsEnds fun hs => ?_
  show RowEnds _ _ (.finish (.call (mk (entryWith g).1 (entryWith g).2) _ [dest] next))
  exact .finish _ ⟨_, _, enters, Or.inl ⟨plain, [dest], next, rfl, one.symm⟩⟩

/-- The first of the two rows of an expression that moves a part ends in the
control of an ordinary node. -/
theorem holdRow_ends {pt : SourcePt} {pi : PosInfo} {m : PartMove} {second : Nat} :
    RowEnds ownedByNoKind (fun why => ¬ L6Stuck why) (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _ (by unfold L6Stuck; decide)
  · generalize m.held = held
    induction held with
    | nil => exact .finish _ True.intro
    | cons w held ih =>
      obtain ⟨x, a⟩ := w
      rw [holdAll]
      exact (operandEnds ownedByNoKind prm src act pi.scope pi.fuel).1 _ _ fun v => .write _ v _ ih

/-! ## The rows at their nodes -/

variable {C : Type} [Code C P] {c : C} {f : Fn T K} {b : BodyView T} {pt : P} {i n : Nat} {facts : TailFacts}

/-- A row that ends as a call of a function with a definition does is the
call node's. -/
theorem nodeRealized_sourceCall (inside : i ≠ b.normalExit) (before : i ≠ b.returnSink)
    (node : b.node i = .call site n) (known : prog.fn? site.callee = some callee) (host : callee.host = false)
    (row : RowEnds (sourceCallEnds r callee site) (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  simp only [NodeRealized, inside, before, node, known, host, Bool.false_eq_true, ↓reduceIte]
  exact row

/-- A row that ends as a call of a host function does is the call node's. -/
theorem nodeRealized_hostCall (inside : i ≠ b.normalExit) (before : i ≠ b.returnSink)
    (node : b.node i = .call site n) (known : prog.fn? site.callee = some callee) (host : callee.host = true)
    (row : RowEnds (hostCallEnds callee) (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  simp only [NodeRealized, inside, before, node, known, host, eq_self, ↓reduceIte]
  exact row

/-- The supplied call's row meets the call case of `NodeRealized`. -/
theorem targetRow_realizes_supplied {entry : SourcePt}
    (row : Code.rowAt c pt act = targetRow mk prm src act scope fuel t as dest (some next))
    (inside : i ≠ b.normalExit) (before : i ≠ b.returnSink) (node : b.node i = .call site n)
    (known : prog.fn? site.callee = some callee) (host : callee.host = false) (kind : t.kind = .supplied entry)
    (enters : r.entry site.callee = some (mk entry [])) (plain : site.starts = false)
    (one : callee.boundary.results.length = 1) : NodeRealized c prog r f b pt act i :=
  nodeRealized_sourceCall inside before node known host
    (by rw [row]; exact targetRow_supplied kind enters plain one)

/-- A starting call's row of a supplied function meets the call case. -/
theorem startTargetRow_realizes {entry : SourcePt} {dest : Option Place}
    (row : Code.rowAt c pt act = startTargetRow mk prm src act scope fuel t as dest (some next))
    (inside : i ≠ b.normalExit) (before : i ≠ b.returnSink) (node : b.node i = .call site n)
    (known : prog.fn? site.callee = some callee) (host : callee.host = false) (kind : t.kind = .supplied entry)
    (enters : r.entry site.callee = some (mk entry [])) (starts : site.starts = true)
    (one : dest.isSome = true → callee.boundary.results.length = 1)
    (release : t.release = resultListWalk (r.states site.callee 0).tc callee.boundary.results) :
    NodeRealized c prog r f b pt act i :=
  nodeRealized_sourceCall inside before node known host
    (by rw [row]; exact startTargetRow_supplied kind enters starts one release)

/-- The host call's row meets the call case of `NodeRealized`. -/
theorem targetRow_realizes_host {fn : HostFn} {writes : List String} {ends : Bool}
    (row : Code.rowAt c pt act = targetRow mk prm src act scope fuel t as dest (some next))
    (inside : i ≠ b.normalExit) (before : i ≠ b.returnSink) (node : b.node i = .call site n)
    (known : prog.fn? site.callee = some callee) (host : callee.host = true)
    (kind : t.kind = .host fn writes ends) (call : DescribesCall t callee site)
    (describes : DescribesHost callee site fn writes ends) : NodeRealized c prog r f b pt act i :=
  nodeRealized_hostCall inside before node known host (by rw [row]; exact targetRow_host kind call describes)

/-- The row of an in-place update by a supplied function meets the call case
of `NodeRealized`. -/
theorem targetUpdateRow_realizes_supplied {u : TargetUpdate} {entry : SourcePt}
    (row : Code.rowAt c pt act = targetUpdateRow mk prm src act scope fuel u (some next))
    (inside : i ≠ b.normalExit) (before : i ≠ b.returnSink) (node : b.node i = .call site n)
    (known : prog.fn? site.callee = some callee) (host : callee.host = false)
    (kind : u.target.kind = .supplied entry) (enters : r.entry site.callee = some (mk entry []))
    (plain : site.starts = false) (one : callee.boundary.results.length = 1) :
    NodeRealized c prog r f b pt act i :=
  nodeRealized_sourceCall inside before node known host
    (by rw [row]; exact targetUpdateRow_supplied kind enters plain one)

/-- The row of an in-place update by a host function meets the call case. -/
theorem targetUpdateRow_realizes_host {u : TargetUpdate} {fn : HostFn} {writes : List String} {ends : Bool}
    (row : Code.rowAt c pt act = targetUpdateRow mk prm src act scope fuel u (some next))
    (inside : i ≠ b.normalExit) (before : i ≠ b.returnSink) (node : b.node i = .call site n)
    (known : prog.fn? site.callee = some callee) (host : callee.host = true)
    (kind : u.target.kind = .host fn writes ends) (call : DescribesCall u.target callee site)
    (describes : DescribesHost callee site fn writes ends) : NodeRealized c prog r f b pt act i :=
  nodeRealized_hostCall inside before node known host
    (by rw [row]; exact targetUpdateRow_host kind call describes)

/-- The transfer's row meets the self-tail case of `NodeRealized`. -/
theorem tailRow_realizes {q : SourcePt} {g : SourceFn}
    (row : Code.rowAt c pt act = tailRow mk prm src info q act scope fuel g as)
    (inside : i ≠ b.normalExit) (before : i ≠ b.returnSink) (node : b.node i = .tail site facts)
    (enters : r.entry f.name = some (mk (entryWith g).1 (entryWith g).2)) :
    NodeRealized c prog r f b pt act i := by
  simp only [NodeRealized, inside, before, node, ↓reduceIte]
  rw [row]
  exact tailRow_ends enters

/-- The row that joins the contexts an activation started, before its
transfer, meets an ordinary node. -/
theorem joinRow_realizes (row : Code.rowAt c pt act = .finish (.join next)) (inside : i ≠ b.normalExit)
    (before : i ≠ b.returnSink) (node : b.node i = .other) : NodeRealized c prog r f b pt act i := by
  simp only [NodeRealized, inside, before, node, ↓reduceIte]
  rw [row]
  exact .finish _ True.intro

/-! ## The places and references a control names -/

variable {places : CodePath → List Place} {contrib : List PathAccess} {reach : StrandReach} {s s' : Store}
  {acc evs : List RowEvent} {ctl : Control P}

private theorem results_bound {dests : List Place} (own : contrib.filter (·.write) = [])
    (binding : ∀ d ∈ dests, ∃ x, d = Place.binding act x) : ResultsTo places act contrib dests := by
  unfold ResultsTo
  simp only [own, eq_self, ↓reduceIte]
  exact binding

/-- The one destination of an update's node is a place of its target. -/
private theorem results_target {q : Place} {w : PathAccess} (own : contrib.filter (·.write) = [w])
    (at_ : q ∈ places w.path) : ResultsTo places act contrib [q] := by
  unfold ResultsTo
  simp only [own, reduceCtorEq, ↓reduceIte]
  refine And.intro rfl ?_
  intro x hx
  obtain rfl := List.eq_of_mem_singleton hx
  exact at_

/-- What a substituted row's write entries name is what one place list for
each write entry's root names, where the two agree at each entry. -/
private theorem writes_flat (G : String → List Place) (F : Entry → List CallEffect) :
    ∀ row : List Entry,
      (∀ e ∈ row, (((F e).map (·.access)).filter (·.write)).flatMap (fun a => places a.path) =
        if (e.cat == .writes) = true then G e.root else []) →
      ((row.filter (·.cat == .writes)).map (·.root)).flatMap G =
        (((row.flatMap F).map (·.access)).filter (·.write)).flatMap fun a => places a.path
  | [], _ => rfl
  | e :: row, h => by
    have here := h e List.mem_cons_self
    have rest := writes_flat G F row fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, List.map_append, List.filter_append, List.flatMap_append, here, ← rest,
      List.filter_cons]
    cases cat : (e.cat == Cat.writes) <;> simp

/-- The places a host call names are those of the write entries of its
substituted row [HOST-3]. -/
private theorem host_writes {fn : HostFn} {writes : List String} {ends : Bool} {hs : List Held}
    {args : List (String × Held)} (call : DescribesCall t callee site)
    (host : DescribesHost callee site fn writes ends) (pass : passArgs t.params hs = .ok args)
    (sel : SelectsPaths places site hs) :
    (writes.flatMap fun x => (((boundArgs (referencesOf t.params) args).lookup x).bind (·.targets)).getD []) =
      hostWritePlaces places ((callee.boundary.substRow site.args).map (·.access)) := by
  obtain ⟨names, values, _⟩ := passArgs_ok _ _ _ pass
  have names' : args.map (·.1) = callee.boundary.params.map (·.name) := by
    rw [names, call.params, List.map_map]
    rfl
  have len : hs.length = site.args.length := by
    rw [← values, List.length_map, call.arity]
    simpa using congrArg List.length names
  rw [host.writes]
  unfold hostWritePlaces Boundary.substRow
  apply writes_flat
  intro e mem
  cases cat : (e.cat == Cat.writes) with
  | false =>
    have none_ : ∀ l : List CallEffect, (∀ x ∈ l, x.access.write = false) →
        ((l.map (·.access)).filter (·.write)).flatMap (fun a => places a.path) = [] := by
      intro l hl
      have : (l.map (·.access)).filter (·.write) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        simp [hl x hx]
      rw [this]
      rfl
    rw [ite_eq_right (by simp)]
    apply none_
    intro x hx
    try dsimp only at hx
    split at hx
    · cases hx
    · split at hx
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        first | exact cat | rfl
      · cases hx
  | true =>
    obtain ⟨steps, i, p, param, arg⟩ := host.whole e mem cat
    have small : i < hs.length := by
      rw [len]
      exact (List.getElem?_eq_some_iff.mp arg).1
    obtain ⟨h, got⟩ : ∃ h, hs[i]? = some h := ⟨_, List.getElem?_eq_getElem small⟩
    obtain ⟨x, hx, selects⟩ := sel i [p] h arg got
    rw [List.mem_singleton.mp hx] at selects
    have found : (boundArgs (referencesOf t.params) args).lookup e.root = some h :=
      passed_lookup _ e.root callee.boundary.params args i h names' param (by rw [values]; exact got)
    simp [param, arg, steps, found, selects]

private theorem enterTarget_control {hs : List Held}
    (hx : execRow reach (enterTarget mk t hs dest (some next)) s acc = .ok s' evs ctl)
    (known : prog.fn? site.callee = some callee) (call : DescribesCall t callee site)
    (host : ∀ fn writes ends, t.kind = .host fn writes ends → DescribesHost callee site fn writes ends)
    (dests : ResultsTo places act contrib [dest]) (sel : SelectsPaths places site hs) :
    CallControlRealized prog places act (.call site n) contrib ctl := by
  unfold enterTarget withPassed at hx
  split at hx
  · rename_i args pass
    cases kind : t.kind with
    | supplied entry =>
      simp only [kind] at hx
      cases finish_ok hx
      exact And.intro dests (passed_refArgs known call.params call.arity pass sel)
    | host fn writes ends =>
      simp only [kind] at hx
      split at hx
      · split at hx
        · cases finish_ok hx
          exact dests
        · exact (outside_not_ok hx).elim
      · cases finish_ok hx
        refine And.intro dests fun g hg => ?_
        rw [known] at hg
        cases hg
        exact host_writes call (host fn writes ends kind) pass sel
  · exact (outside_not_ok hx).elim

/-- The control of a call of a function with no source body names one of the
caller's bindings for its result, passes each reference argument to its
parameter and the parameter's entry target, and gives a host the places of
its substituted row's write entries. -/
theorem targetRow_control
    (hx : execRow reach (targetRow mk prm src act scope fuel t as dest (some next)) s acc = .ok s' evs ctl)
    (known : prog.fn? site.callee = some callee) (call : DescribesCall t callee site)
    (host : ∀ fn writes ends, t.kind = .host fn writes ends → DescribesHost callee site fn writes ends)
    (binding : ∃ x, dest = Place.binding act x) (own : contrib.filter (·.write) = [])
    (sel : ∀ hs, ArgsGive reach prm src act scope fuel as s acc hs → SelectsPaths places site hs) :
    CallControlRealized prog places act (.call site n) contrib ctl := by
  unfold targetRow at hx
  obtain ⟨hs, s₁, acc₁, gave, went⟩ := atoms_give hx
  exact enterTarget_control went known call host
    (results_bound own fun d hd => by cases List.mem_singleton.mp hd; exact binding) (sel hs gave)

/-- The control of an in-place update by a function with no source body names
the place the row located for its result, a place of the target the node
contributes the write of [OP-12], and its arguments as any call's. -/
theorem targetUpdateRow_control {u : TargetUpdate} {w : PathAccess}
    (hx : execRow reach (targetUpdateRow mk prm src act scope fuel u (some next)) s acc = .ok s' evs ctl)
    (known : prog.fn? site.callee = some callee) (call : DescribesCall u.target callee site)
    (host : ∀ fn writes ends, u.target.kind = .host fn writes ends → DescribesHost callee site fn writes ends)
    (own : contrib.filter (·.write) = [w])
    (gives : ∀ q hs, UpdateGives reach prm src act scope fuel u s acc q hs →
      q ∈ places w.path ∧ SelectsPaths places site hs) :
    CallControlRealized prog places act (.call site n) contrib ctl := by
  unfold targetUpdateRow at hx
  obtain ⟨q, hs, s₁, acc₁, gave, went⟩ :=
    update_gives (k := fun (x : Place × List Held) => enterTarget mk u.target x.2 x.1 (some next)) hx
  obtain ⟨target, sel⟩ := gives q hs gave
  exact enterTarget_control went known call host (results_target own target) sel

/-- The control of a starting call of a supplied function. -/
theorem startTargetRow_control {dest : Option Place}
    (hx : execRow reach (startTargetRow mk prm src act scope fuel t as dest (some next)) s acc = .ok s' evs ctl)
    (known : prog.fn? site.callee = some callee) (call : DescribesCall t callee site)
    (binding : ∀ d ∈ dest.toList, ∃ x, d = Place.binding act x) (own : contrib.filter (·.write) = [])
    (sel : ∀ hs, ArgsGive reach prm src act scope fuel as s acc hs → SelectsPaths places site hs) :
    CallControlRealized prog places act (.call site n) contrib ctl := by
  unfold startTargetRow at hx
  obtain ⟨hs, args, s₁, acc₁, evaluated, pass, went⟩ := passed_give hx
  have gave : ArgsGive reach prm src act scope fuel as s acc hs := ⟨s₁, acc₁, evaluated⟩
  try dsimp only at went
  split at went
  · exact (outside_not_ok went).elim
  · cases kind : t.kind with
    | supplied entry =>
      simp only [kind] at went
      cases finish_ok went
      exact And.intro (results_bound own binding) (passed_refArgs known call.params call.arity pass (sel hs gave))
    | host fn writes ends =>
      simp only [kind] at went
      exact (outside_not_ok went).elim

/-- A self-tail transfer passes each reference argument to its parameter and
the parameter's entry target, so a path rooted at the parameter selects in
the next activation what it was passed [FN-10, REF-1]. -/
theorem tailRow_control {q : SourcePt} {g : SourceFn}
    (hx : execRow reach (tailRow mk prm src info q act scope fuel g as) s acc = .ok s' evs ctl)
    (known : prog.fn? site.callee = some callee)
    (params : g.modes = callee.boundary.params.map fun p => (p.name, p.mode))
    (arity : site.args.length = g.modes.length)
    (sel : ∀ hs, ArgsGive reach prm src act scope fuel as s acc hs → SelectsPaths places site hs) :
    CallControlRealized prog places act (.tail site facts) contrib ctl := by
  unfold tailRow at hx
  obtain ⟨hs, args, s₁, acc₁, gave, pass, went⟩ := passed_give hx
  cases finish_ok went
  exact passed_refArgs known params arity pass (sel hs ⟨s₁, acc₁, gave⟩)

/-- The control of a call of a source function names one of the caller's
bindings for its result and passes each reference argument to its parameter
and the parameter's entry target. -/
theorem callRow_control {g : SourceFn} {named : List (String × Tree)}
    (hx : execRow reach (callRow mk prm src act scope fuel g named [dest] (some next)) s acc = .ok s' evs ctl)
    (known : prog.fn? site.callee = some callee)
    (names : named.map (·.1) = callee.boundary.params.map (·.name)) (arity : site.args.length = named.length)
    (refer : ∀ (k : Nat) (paths : List CodePath) (p : BoundaryParam T), site.args[k]? = some (.ref paths) →
      callee.boundary.params[k]? = some p → p.name ∈ g.refParams)
    (binding : ∃ x, dest = Place.binding act x) (own : contrib.filter (·.write) = [])
    (sel : ∀ hs, ArgsGive reach prm src act scope fuel (named.map (·.2)) s acc hs → SelectsPaths places site hs) :
    CallControlRealized prog places act (.call site n) contrib ctl := by
  unfold callRow withArgs at hx
  obtain ⟨hs, s₁, acc₁, gave, went⟩ := atoms_give hx
  have went' : execRow reach (.finish (.call (mk (entryWith g).1 (entryWith g).2)
      (boundArgs g.refParams ((named.map (·.1)).zip hs)) [dest] next)) s₁ acc₁ = .ok s' evs ctl := went
  cases finish_ok went'
  have len : hs.length = (named.map (·.1)).length := by rw [given_length gave, List.length_map, List.length_map]
  refine And.intro (results_bound own fun d hd => by cases List.mem_singleton.mp hd; exact binding)
    (bound_refArgs known ?_ (List.map_snd_zip (Nat.le_of_eq len)) ?_ (sel hs gave)
      fun k paths p _ ref hp _ _ => refer k paths p ref hp)
  · rw [List.map_fst_zip (Nat.le_of_eq len.symm)]
    exact names
  · rw [List.length_zip, len, Nat.min_self, List.length_map]
    exact arity

end rows

/-! ## Which rows the statements take -/

section statements

variable {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {info : PosLookup} {pt : SourcePt}
  {act : ActId} {f : SourceFn} {pi : PosInfo} {e : Tree} {as : List Tree}

set_option maxHeartbeats 1000000 in
/-- A return of a self-tail transfer in a function that starts no whole
statement takes the transfer's row at once. -/
theorem stmtRow_tail (kind : pi.stmt.prod = "return_stmt")
    (sole : pi.stmt.kids.filter (·.prod == "expr") = [e]) (self : tailArgs prm src f e = some as)
    (outside : atomicAround f.body pt.pos = none) (first : pt.phase = 0) (starts : startsWhole f.body = false) :
    stmtRow mk prm src info pt act f pi = tailRow mk prm src info pt act pi.scope pi.fuel f as := by
  simp only [stmtRow, kind, sole, self, outside, first, starts, Option.isSome_none, Bool.false_eq_true,
    beq_self_eq_true, eq_self, Bool.true_or, Bool.and_false, show ¬ leavePhase 0 ≤ 0 from by decide, ↓reduceIte]

set_option maxHeartbeats 1000000 in
/-- In a function that starts a call as a whole statement, the first row of
such a return only joins the contexts the activation started. -/
theorem stmtRow_tail_join (kind : pi.stmt.prod = "return_stmt")
    (sole : pi.stmt.kids.filter (·.prod == "expr") = [e]) (self : tailArgs prm src f e = some as)
    (outside : atomicAround f.body pt.pos = none) (first : pt.phase = 0) (starts : startsWhole f.body = true) :
    stmtRow mk prm src info pt act f pi = .finish (.join (mk { pt with phase := 16 } [])) := by
  simp only [stmtRow, kind, sole, self, outside, first, starts, Option.isSome_none, Bool.false_eq_true,
    beq_self_eq_true, eq_self, Bool.true_or, Bool.and_true, show ¬ leavePhase 0 ≤ 0 from by decide, ↓reduceIte]

set_option maxHeartbeats 1000000 in
/-- After that join the return takes the transfer's row. -/
theorem stmtRow_tail_after (kind : pi.stmt.prod = "return_stmt")
    (sole : pi.stmt.kids.filter (·.prod == "expr") = [e]) (self : tailArgs prm src f e = some as)
    (outside : atomicAround f.body pt.pos = none) (joined : pt.phase = 16) :
    stmtRow mk prm src info pt act f pi = tailRow mk prm src info pt act pi.scope pi.fuel f as := by
  simp only [stmtRow, kind, sole, self, outside, joined, Option.isSome_none, Bool.false_eq_true,
    beq_self_eq_true, eq_self, Bool.or_true, Bool.false_and, Nat.reduceBEq,
    show ¬ leavePhase 0 ≤ 16 from by decide, ↓reduceIte]

set_option maxHeartbeats 1000000 in
/-- An in-place update by a function with no source body takes the update's
row at once. -/
theorem stmtRow_update {u : TargetUpdate} (kind : pi.stmt.prod = "set_stmt") (source : updateOf prm src pi.stmt = none)
    (update : targetUpdateOf? prm src pt.fn pi.stmt = some u) (first : pt.phase = 0) :
    stmtRow mk prm src info pt act f pi =
      targetUpdateRow mk prm src act pi.scope pi.fuel u
        (pi.next.map fun q =>
          let c := stmtContinuation info f pt.pos q
          mk { fn := pt.fn, pos := c.1.1, phase := c.1.2 } c.2) := by
  simp only [stmtRow, kind, source, update, first, beq_self_eq_true,
    show ¬ leavePhase 0 ≤ 0 from by decide, ↓reduceIte] <;> rfl

set_option maxHeartbeats 1000000 in
/-- After the call the update only takes the statement's edge: the call has
written its result at the target. -/
theorem stmtRow_updated {u : TargetUpdate} (kind : pi.stmt.prod = "set_stmt")
    (source : updateOf prm src pi.stmt = none) (update : targetUpdateOf? prm src pt.fn pi.stmt = some u)
    (after : pt.phase = 1) :
    stmtRow mk prm src info pt act f pi = edge mk prm info f act pt.pos 1 [] pi.next := by
  simp only [stmtRow, kind, source, update, after, Nat.reduceBEq, Bool.false_eq_true,
    show ¬ leavePhase 0 ≤ 1 from by decide, ↓reduceIte]

/-- The expression the stage of a result list evaluates, with its scope: the
list's own, or, once the owner of a part it moves is released, the expression
over the values its first row holds. -/
def StageExpr (pt : SourcePt) (pi : PosInfo) (e : Tree) (second : Bool) (scope : List (String × String))
    (value : Tree) : Prop :=
  (partMove? pi.scope (.node "return_stmt" [e]) = none ∧ scope = pi.scope ∧ value = e) ∨
    ∃ m, partMove? pi.scope (.node "return_stmt" [e]) = some m ∧ second = true ∧
      scope = m.names pt.pos ++ pi.scope ∧ value = (rowExprs m.stmt).headD e

/-- The stage of a call of a function with no source body is the row of that
call into the expression's own hidden binding, whose node is the relation's
(`targetRow_supplied`, `targetRow_host`, `targetRow_control`). -/
theorem listRow_target {es : List Tree} {i : Nat} {second : Bool} {scope : List (String × String)} {value : Tree}
    {t : CallTarget} (at_ : es[i]? = some e) (stage : StageExpr pt pi e second scope value)
    (plain : callOf prm src value = none) (names : instanceOf? prm src pt.fn none value = some (t, as)) :
    ∃ next, listRow mk prm src pt act pi es i second =
      targetRow mk prm src act scope pi.fuel t as (listSlot act i) (some next) := by
  refine ⟨mk { pt with phase := afterListed es.length i } [], ?_⟩
  rcases stage with ⟨whole, rfl, rfl⟩ | ⟨m, moves, rfl, rfl, rfl⟩
  · simp only [listRow, at_, whole, plain, names]
  · simp only [listRow, at_, moves, plain, names, ↓reduceIte]

/-- The stage of a call of a source function is the row of that call into the
expression's own hidden binding (`callRow_ends`, `callRow_control`). -/
theorem listRow_call {es : List Tree} {i : Nat} {second : Bool} {scope : List (String × String)} {value : Tree}
    {g : SourceFn} {named : List (String × Tree)} (at_ : es[i]? = some e)
    (stage : StageExpr pt pi e second scope value) (calls : callOf prm src value = some (g, named)) :
    ∃ next, listRow mk prm src pt act pi es i second =
      callRow mk prm src act scope pi.fuel g named [listSlot act i] (some next) := by
  refine ⟨mk { pt with phase := afterListed es.length i } [], ?_⟩
  rcases stage with ⟨whole, rfl, rfl⟩ | ⟨m, moves, rfl, rfl, rfl⟩
  · simp only [listRow, at_, whole, calls]
  · simp only [listRow, at_, moves, calls, ↓reduceIte]

/-- The hidden binding of a result list's expression is one of its
activation's. -/
theorem listSlot_binding (act : ActId) (i : Nat) : ∃ x, listSlot act i = Place.binding act x := ⟨_, rfl⟩

end statements

end Kernel
