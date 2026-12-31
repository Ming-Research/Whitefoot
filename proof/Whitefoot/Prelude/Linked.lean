module

public import Whitefoot.Prelude.Statements

/-!
# Supplied definitions stay in their function (PRE-1)

Every way a supplied definition's rows can end is a return of its one value
or a control that goes on at the definition's own continuation. The
operations are built from a few row builders, each of which ends as its
continuation does, so the proof follows the builders and then the table of
supplied functions.
-/

@[expose] public section


namespace Kernel.Prelude

variable {P : Type}

/-- The controls of a supplied definition that go on in the same
frame. Results, handles consumed by close and pending releases are
all at bindings of this activation. -/
inductive PrivateControl (a : ActId) (next : P) : Control P → Prop where
  | create {kind walk v} : PrivateControl a next (.create kind walk v (resultPlace a) next)
  | share {o} : PrivateControl a next (.share o (resultPlace a) next)
  | input : PrivateControl a next (.input (resultPlace a) next)
  | close {x} : PrivateControl a next (.close (Place.binding a x) (resultPlace a) next)
  | exit {ends work} (own : ∀ p ∈ work, ∃ x, p.1 = Place.binding a x) :
      PrivateControl a next (.scopeExit ends work next)

/-- A supplied row returns a single value or uses a private control
with an existing continuation. -/
def Ends (next : P) (cont : Prop) (a : ActId) (ctl : Control P) : Prop :=
  (PrivateControl a next ctl ∧ cont) ∨ ∃ v, ctl = .ret [v]

abbrev Fine (ctl : Control P → Prop) (row : Row P) : Prop :=
  RowEnds ctl (fun why => ¬ L6Stuck why) row

/-- Take the row apart until a builder with its own lemma is met. -/
local macro "row_ends" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact .outside _ (by unfold L6Stuck; decide)
    | exact .finish _ (.inr ⟨_, rfl⟩)
    | refine RowEnds.read _ _ fun _ => ?_
    | refine RowEnds.consume _ _ fun _ => ?_
    | refine RowEnds.claim _ _ _ fun _ => ?_
    | refine RowEnds.write _ _ _ ?_
    | split)

/-! ## The builders -/

section builders
variable {ctl : Control P → Prop}

private theorem foldr_ends {α : Type} {f : α → Row P → Row P} {last : Row P}
    (step : ∀ x rest, Fine ctl rest → Fine ctl (f x rest)) (h : Fine ctl last) (xs : List α) :
    Fine ctl (xs.foldr f last) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact step x _ ih

private theorem readKeyBytes_ends (ps : List Place) (k : MapKey → Row P) (h : ∀ b, Fine ctl (k b)) :
    Fine ctl (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact h []
  | cons p ps ih =>
    unfold Row.readKeyBytes
    row_ends
    exact ih _ fun _ => h _

private theorem readKeySet_ends (q : Place) (k : KeySet → Row P) (h : ∀ s, Fine ctl (k s)) :
    Fine ctl (Row.readKeySet q k) := by
  unfold Row.readKeySet
  row_ends
  exact h _

private theorem mapCount_ends (m : Held) (k : Nat → Row P) (h : ∀ n, Fine ctl (k n)) :
    Fine ctl (Row.mapCount m k) := by
  unfold Row.mapCount
  row_ends
  exact h _

private theorem keySetInsert_ends (input : MapInputs) (t b : Held) (k : Nat → Row P)
    (h : ∀ n, Fine ctl (k n)) : Fine ctl (Row.keySetInsert input t b k) := by
  unfold Row.keySetInsert
  split
  · refine readKeySet_ends _ _ fun _ => readKeyBytes_ends _ _ fun _ => ?_
    row_ends
    exact h _
  · row_ends

private theorem writeBytes_ends (ps : List Place) (bs : MapKey) (next : Row P) (h : Fine ctl next) :
    Fine ctl (Row.writeBytes ps bs next) := by
  induction ps generalizing bs with
  | nil =>
    cases bs with
    | nil => simpa only [Row.writeBytes] using h
    | cons b bs =>
      unfold Row.writeBytes
      row_ends
  | cons p ps ih =>
    cases bs with
    | nil => simpa only [Row.writeBytes] using h
    | cons b bs =>
      unfold Row.writeBytes
      exact .write _ _ _ (ih bs)

private theorem keySetReadKey_ends (keys : Held) (i : Nat) (out : Held) (k : Nat → Row P)
    (h : ∀ n, Fine ctl (k n)) : Fine ctl (Row.keySetReadKey keys i out k) := by
  unfold Row.keySetReadKey
  split
  · refine readKeySet_ends _ _ fun _ => ?_
    split
    · exact writeBytes_ends _ _ _ (h _)
    · row_ends
  · row_ends

private theorem mapScan_ends (input : MapInputs) (m ks : Held) (c e : Nat) (limit : Option Nat)
    (k : ScanStep → Row P) (h : ∀ s, Fine ctl (k s)) : Fine ctl (Row.mapScan input m ks c e limit k) := by
  unfold Row.mapScan
  split
  · refine .read _ _ fun _ => ?_
    split
    · refine readKeySet_ends _ _ fun _ => ?_
      split
      · exact h _
      · exact .write _ _ _ (h _)
      · row_ends
    · row_ends
  · row_ends

private theorem lengths_ends (ps : List Place) (k : List Nat → Row P) (h : ∀ ns, Fine ctl (k ns)) :
    Fine ctl (lengths ps k) := by
  induction ps generalizing k with
  | nil => exact h []
  | cons p ps ih =>
    unfold lengths
    row_ends
    exact ih _ fun _ => h _

private theorem operands_ends (hs : List Held) (k : List Owned → List (Place × Owned) → Row P)
    (h : ∀ vs ws, Fine ctl (k vs ws)) : Fine ctl (operands hs k) := by
  induction hs generalizing k with
  | nil => exact h [] []
  | cons x xs ih =>
    cases x with
    | owned v =>
      unfold operands
      exact ih _ fun _ _ => h _ _
    | ref p ks =>
      unfold operands
      refine .read _ _ fun _ => ?_
      split
      · exact ih _ fun _ _ => h _ _
      · row_ends
    | range =>
      unfold operands
      row_ends

private theorem extendWindow_ends (q : Place) (a b : Owned) (i : Option Nat) (next : Row P)
    (h : Fine ctl next) : Fine ctl (extendWindow q a b i next) := by
  unfold extendWindow
  split
  · refine foldr_ends (fun _ rest hr => ?_) (.write _ _ _ h) _
    dsimp only
    split
    · exact .write _ _ _ hr
    · row_ends
  · row_ends

private theorem shortenWindow_ends (q : Place) (a b : Owned) (next : Row P)
    (h : Fine ctl next) : Fine ctl (shortenWindow q a b next) := by
  unfold shortenWindow
  split
  · exact foldr_ends (fun _ _ hr => .consume _ _ fun _ => hr) (.write _ _ _ h) _
  · row_ends

private theorem writeWindows_ends (op : WinOp) (at_ : Option Nat) (ws : List (Place × Owned)) :
    ∀ (i : Nat) (vs : List Owned) (next : Row P), Fine ctl next →
      Fine ctl (writeWindows op at_ i ws vs next) := by
  induction ws with
  | nil =>
    intro i vs next h
    cases vs with
    | nil => simpa only [writeWindows] using h
    | cons =>
      unfold writeWindows
      row_ends
  | cons w ws ih =>
    intro i vs next h
    cases vs with
    | nil =>
      unfold writeWindows
      row_ends
    | cons v vs =>
      unfold writeWindows
      dsimp only
      split
      · exact .write _ _ _ (ih _ _ _ h)
      · split
        · exact shortenWindow_ends _ _ _ _ (ih _ _ _ h)
        · exact extendWindow_ends _ _ _ _ _ (ih _ _ _ h)

private theorem natArg_ends (v : Held) (k : Nat → Row P) (h : ∀ n, Fine ctl (k n)) : Fine ctl (natArg v k) := by
  unfold natArg
  row_ends
  exact h _

private theorem takeArg_ends (tc : TypeCells Ty) (a : ActId) (p : BoundaryParam Ty) (k : Held → Row P)
    (h : ∀ x, Fine ctl (k x)) : Fine ctl (takeArg tc a p k) := by
  unfold takeArg
  dsimp only
  split
  · exact .consume _ _ h
  · exact .read _ _ h

private theorem takeArgs_ends (tc : TypeCells Ty) (a : ActId) (ps : List (BoundaryParam Ty)) (k : List Held → Row P)
    (h : ∀ hs, Fine ctl (k hs)) : Fine ctl (takeArgs tc a ps k) := by
  induction ps generalizing k with
  | nil => exact h []
  | cons p ps ih =>
    unfold takeArgs
    exact takeArg_ends _ _ _ _ fun _ => ih _ fun _ => h _

end builders

/-! ## The operations -/

section operations
variable {next : P} {cont : Prop} {act : ActId}

private theorem ret_ends (v : Owned) : Fine (Ends next cont act) (ret v) := .finish _ (.inr ⟨_, rfl⟩)

private theorem variantResult_ends (n : String) (vs : List Owned) :
    Fine (Ends next cont act) (variantResult n vs) := by
  unfold variantResult
  split
  · exact ret_ends _
  · row_ends

private theorem takeResult_ends (a : ActId) : Fine (Ends next cont a) (takeResult a) := by
  unfold takeResult
  refine .consume _ _ fun _ => ?_
  split
  · exact ret_ends _
  · row_ends

private theorem objectOp_ends (hc : cont) (op : ObjectOp) (h : Held) (a : ActId) :
    Fine (Ends next cont a) (op.apply h (resultPlace a) next) := by
  unfold ObjectOp.apply
  split
  · exact .finish _ (.inl ⟨.create, hc⟩)
  · row_ends
  · refine .read _ _ fun _ => ?_
    split
    · exact .finish _ (.inl ⟨.share, hc⟩)
    · row_ends
  · row_ends

private theorem decision_ends (h : Held) (wish : Option Owned) : Fine (Ends next cont act) (decision h wish) := by
  have done : ∀ x : Held, Fine (Ends next cont act) (match x with
      | .owned v => ret (P := P) v
      | _ => .outside "invalid decision word") := by
    intro x
    split
    · exact ret_ends _
    · row_ends
  unfold decision
  split
  · refine .read _ _ fun _ => ?_
    split
    · dsimp only
      split
      · exact .read _ _ done
      · exact .claim _ _ _ fun _ => done _
    · row_ends
  · row_ends

private theorem exit_ends (hc : cont) (ends : List String) (work : List (Place × (Owned → List ObjId)))
    (own : ∀ p ∈ work, ∃ x, p.1 = Place.binding act x) :
    Fine (Ends next cont act) (.finish (.scopeExit ends work next)) :=
  .finish _ (.inl ⟨.exit own, hc⟩)

private theorem single_exit (hc : cont) (ends : List String) (x : String) (walk : Owned → List ObjId) :
    Fine (Ends next cont act) (.finish (.scopeExit ends [(Place.binding act x, walk)] next)) := by
  apply exit_ends hc
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨x, rfl⟩

private theorem clearMap_ends (hc : cont) (a : ActId) (m : Held) (walk : Owned → List ObjId) :
    Fine (Ends next cont a) (clearMap a m walk next) := by
  unfold clearMap
  split
  · refine .read _ _ fun _ => ?_
    split
    · split
      · exact .write _ _ _ (.write _ _ _ (single_exit hc _ _ _))
      · row_ends
    · row_ends
  · row_ends

private theorem scanResult_ends (within : Bool) (s : ScanStep) : Fine (Ends next cont act) (scanResult within s) := by
  unfold scanResult
  split
  · split
    · exact variantResult_ends _ _
    · exact ret_ends _
  · exact variantResult_ends _ _

private theorem scan_ends (inputs : Inputs) (m c ks : Held) (limit : Option Nat) (e : Held) :
    Fine (Ends next cont act) (scan inputs m c ks limit e) := by
  unfold scan
  split
  · exact natArg_ends _ _ fun _ => mapScan_ends _ _ _ _ _ _ _ (scanResult_ends _)
  · row_ends

private theorem withReport_ends (inputs : Inputs) (name : String) (args : List Held) (r : Held) :
    Fine (Ends next cont act) (withReport inputs name args r) := by
  unfold withReport
  split
  · exact natArg_ends _ _ fun _ => natArg_ends _ _ fun _ => ret_ends _
  · refine readKeySet_ends _ _ fun _ => natArg_ends _ _ fun _ => ?_
    split
    · exact ret_ends _
    · row_ends
  · exact scan_ends _ _ _ _ _ _
  · exact natArg_ends _ _ fun _ => scan_ends _ _ _ _ _ _
  · row_ends

private theorem constructed_ends (v : Option Owned) : Fine (Ends next cont act) (constructed v) := by
  unfold constructed
  row_ends

private theorem clearExit_ends (hc : cont) (a : ActId) (walk : Owned → List ObjId) (vs : List Owned) :
    Fine (Ends next cont a) (clearExit a walk vs next) := by
  unfold clearExit
  refine foldr_ends (fun _ _ h => .write _ _ _ h) (exit_ends hc _ _ ?_) _
  intro p hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨x.1, rfl⟩

private theorem window_ends (tc : TypeCells Ty) (row : WindowRow) (tys : List Ty) (a : ActId) (args : List Held)
    (hc : (row.op == .clear) = true → cont) : Fine (Ends next cont a) (window tc row tys a args next) := by
  unfold window
  refine operands_ends _ _ fun vs ws => ?_
  split
  · row_ends
  · refine writeWindows_ends _ _ _ _ _ _ ?_
    split
    next clear =>
      split
      · exact clearExit_ends (hc clear) _ _ _
      · row_ends
    · exact ret_ends _

private theorem freeEmpty_ends (hc : cont) (tc : TypeCells Ty) (t : Ty) (a : ActId) (x : String) :
    Fine (Ends next cont a) (freeEmpty tc t a x next) := by
  unfold freeEmpty
  refine .read _ _ fun _ => ?_
  split
  · split
    · exact single_exit hc _ _ _
    · row_ends
  · row_ends

private theorem construction_ends {tc : TypeCells Ty} {name : String} {ts : List Ty} {cs : List CArg}
    {result : Ty} {build : List Held → Row P} (h : construction tc name ts cs result = some build)
    (args : List Held) : Fine (Ends next cont act) (build args) := by
  unfold construction at h
  split at h
  · cases Option.some.inj h
    dsimp only
    split
    · exact constructed_ends _
    · row_ends
  iterate 5
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      dsimp only
      split <;> first | exact constructed_ends _ | row_ends
    · cases h
  · cases Option.some.inj h
    dsimp only
    split
    · exact constructed_ends _
    · row_ends
  · cases Option.some.inj h
    dsimp only
    split
    · exact lengths_ends _ _ fun _ => constructed_ends _
    · row_ends
  iterate 3
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    dsimp only
    split
    · exact constructed_ends _
    · row_ends
  · split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      exact constructed_ends _
    · cases h
  · cases h

end operations

/-! ## The table of supplied functions -/

/-- What `supply` gives: the function's own definition at its entry, whose
rows end at its continuation, if it has one, or in a return. -/
structure Stays (d : Definition P) (fn : Fn Ty RelClause) (entry next : P) : Prop where
  same : d.fn = fn
  at_ : d.entry = entry
  results : fn.boundary.results.length = 1
  first : ∀ a, Fine (Ends next (d.after.isSome = true) a) (d.first a)
  after : ∀ row, d.after = some row → ∀ a, Fine (Ends next True a) (row a)

private theorem object_stays {tc : TypeCells Ty} {fn : Fn Ty RelClause} (one : fn.boundary.results.length = 1)
    (p : BoundaryParam Ty) (op : ObjectOp) (entry next : P) : Stays (objectDefinition tc fn p op entry next) fn entry next := by
  refine ⟨rfl, rfl, one, fun a => ?_, fun row h a => ?_⟩
  · unfold objectDefinition
    exact takeArg_ends _ _ _ _ fun _ => objectOp_ends rfl _ _ _
  · cases h
    exact takeResult_ends a

private theorem once_stays {tc : TypeCells Ty} {fn : Fn Ty RelClause} (one : fn.boundary.results.length = 1)
    {row : List Held → Row P} (entry next : P) (h : ∀ a hs, Fine (Ends next False a) (row hs)) :
    Stays { fn, entry, first := fun a => takeArgs tc a fn.boundary.params row } fn entry next :=
  ⟨rfl, rfl, one, fun a => takeArgs_ends _ _ _ _ fun hs => RowEnds.weaken (by
      rintro c (⟨_, z⟩ | r)
      · exact z.elim
      · exact .inr r) (h a hs), fun _ h => nomatch h⟩

private theorem two_stays {fn : Fn Ty RelClause} (one : fn.boundary.results.length = 1)
    {first after : ActId → Row P} (entry next : P) (h : ∀ a, Fine (Ends next True a) (first a))
    (k : ∀ a, Fine (Ends next True a) (after a)) :
    Stays { fn, entry, first, after := some after } fn entry next :=
  ⟨rfl, rfl, one, fun a => RowEnds.weaken (by
      rintro c (⟨x, _⟩ | r)
      · exact .inl ⟨x, rfl⟩
      · exact .inr r) (h a), fun _ h => by cases h; exact k⟩

private theorem leave_ends {next : P} (a : ActId) : Fine (Ends next True a) (ret .unit) := ret_ends _

private theorem object_supply {tc : TypeCells Ty} {fn : Fn Ty RelClause} {p : BoundaryParam Ty} {entry next : P}
    {d : Definition P} (one : fn.boundary.results.length = 1)
    (h : supplyObject tc fn p entry next = some d) : Stays d fn entry next := by
  unfold supplyObject at h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h
    exact object_stays one _ _ _ _
  split at h
  · obtain rfl := Option.some.inj h
    exact two_stays one _ _ (fun _ => .write _ _ _
      (.finish _ (.inl ⟨.close, trivial⟩))) takeResult_ends
  split at h
  · obtain rfl := Option.some.inj h
    exact two_stays one _ _ (fun _ => single_exit trivial _ _ _) leave_ends
  split at h
  · obtain rfl := Option.some.inj h
    exact two_stays one _ _ (fun _ => .read _ _ fun _ => clearMap_ends trivial _ _ _) leave_ends
  · cases h

private theorem window_supply {tc : TypeCells Ty} {fn : Fn Ty RelClause} {types : List Ty} {row : WindowRow}
    {entry next : P} {d : Definition P} (one : fn.boundary.results.length = 1)
    (h : supplyWindow tc fn types row entry next = some d) : Stays d fn entry next := by
  unfold supplyWindow at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · obtain rfl := Option.some.inj h
        exact two_stays one _ _ (fun _ => freeEmpty_ends trivial _ _ _ _) leave_ends
      · cases h
    · split at h
      · obtain rfl := Option.some.inj h
        exact two_stays one _ _ (fun _ => takeArgs_ends _ _ _ _ fun _ => window_ends _ _ _ _ _ fun _ => trivial)
          leave_ends
      · rename_i other
        obtain rfl := Option.some.inj h
        exact ⟨rfl, rfl, one, fun _ => takeArgs_ends _ _ _ _ fun _ =>
          window_ends _ _ _ _ _ fun clear => absurd clear other, fun _ h => nomatch h⟩
  · cases h

private theorem named_supply {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause} {entry next : P}
    {d : Definition P} (one : fn.boundary.results.length = 1)
    (h : supplyNamed tc inputs fn entry next = some d) : Stays d fn entry next := by
  have claimed : ∀ v : Option Owned, Stays (once tc fn entry fun
      | [h] => decision h v
      | _ => .outside "decision argument count") fn entry next := by
    intro v
    refine once_stays one _ _ fun _ hs => ?_
    split
    · exact decision_ends _ _
    · row_ends
  have scanned : Stays
      { fn, entry
        first := fun a => Row.finish (.input (resultPlace a) next)
        after := some fun a => Row.consume (resultPlace a) fun report =>
          takeArgs tc a fn.boundary.params fun args => withReport inputs fn.name args report } fn entry next :=
    two_stays one _ _ (fun _ => .finish _ (.inl ⟨.input, trivial⟩))
      fun _ => .consume _ _ fun _ => takeArgs_ends _ _ _ _ fun _ => withReport_ends _ _ _ _
  unfold supplyNamed at h
  split at h
  · obtain rfl := Option.some.inj h
    refine once_stays one _ _ fun _ hs => ?_
    split
    · exact .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ (ret_ends _))
    · row_ends
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact two_stays one _ _ (fun _ => .finish _ (.inl ⟨.create, trivial⟩)) takeResult_ends
  · obtain rfl := Option.some.inj h
    exact claimed none
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact claimed (some v)
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact claimed (some v)
  · obtain rfl := Option.some.inj h
    refine once_stays one _ _ fun _ hs => ?_
    split
    · exact natArg_ends _ _ fun _ => ret_ends _
    · row_ends
  · obtain rfl := Option.some.inj h
    refine once_stays one _ _ fun _ hs => ?_
    split
    · exact mapCount_ends _ _ fun _ => ret_ends _
    · row_ends
  · obtain rfl := Option.some.inj h
    refine once_stays one _ _ fun _ hs => ?_
    split
    · exact keySetInsert_ends _ _ _ _ fun _ => ret_ends _
    · row_ends
  · obtain rfl := Option.some.inj h
    refine once_stays one _ _ fun _ hs => ?_
    split
    · exact natArg_ends _ _ fun _ => keySetReadKey_ends _ _ _ _ fun _ => ret_ends _
    · row_ends
  iterate 4
    · obtain rfl := Option.some.inj h
      exact scanned
  · cases h

private theorem supply_stays {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause} {types : List Ty}
    {consts : List CArg} {entry next : P} {d : Definition P}
    (h : supply tc inputs fn types consts entry next = some d) : Stays d fn entry next := by
  unfold supply at h
  split at h
  · rename_i ok
    have one : fn.boundary.results.length = 1 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ok.2
    dsimp only at h
    split at h
    · rename_i object
      obtain rfl := Option.some.inj h
      split at object
      · exact object_supply one object
      · cases object
    split at h
    · exact window_supply one h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i built
        obtain rfl := Option.some.inj h
        exact once_stays one _ _ (fun _ => construction_ends built)
      · exact named_supply one h
  · cases h

/-! ## Linking -/

private theorem mapM_at {α β : Type} {g : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM g = some ys → ∀ (i : Nat) (y : β), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ g x = some y := by
  intro xs
  induction xs with
  | nil =>
    intro ys h i y hy
    cases Option.some.inj h
    cases hy
  | cons x xs ih =>
    intro ys h i y hy
    rw [List.mapM_cons] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hzs, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    cases i with
    | zero =>
      cases hy
      exact ⟨x, rfl, hz⟩
    | succ i => exact ih hzs i y hy

/-- Recover the selected declaration and the row builder before the
linker renamed the definition. The index is the one in the call point. -/
theorem linkedDefinition {inv : Inventory} {inputs : Inputs} {start : P} {apps : List Application}
    {source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P)} {code : LinkedCode P}
    (h : LinkedCode.ofInstances inv inputs start apps source = some code)
    {i : Nat} {d : Definition (CallPoint P)} (hd : code.definitions[i]? = some d) :
    ∃ (app : Application) (selected : Specialization) (orig : Definition (CallPoint P)),
      apps[i]? = some app ∧ specializationOf app.name app.types app.consts inv = some selected ∧
      supply { L3.actualCells inv L3.segmentsLengths with entryOrder := inputs.maps.releases }
        inputs selected.fn app.types selected.consts (.enter i) (.resume i) = some orig ∧
      d = { orig with fn := { orig.fn with name := app.id }, selected := some selected } := by
  unfold LinkedCode.ofInstances at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ds, linked, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have hd : ds[i]? = some d := hd
  obtain ⟨⟨app, k⟩, at_, made⟩ := mapM_at linked i d hd
  rw [List.getElem?_zipIdx] at at_
  obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp at_
  have pos : k = i := by simpa using (congrArg Prod.snd eq).symm
  have index := found.trans (congrArg some (congrArg Prod.fst eq))
  subst pos
  obtain ⟨selected, chose, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨d', built, made⟩ := Option.bind_eq_some_iff.mp made
  exact ⟨app, selected, d', index, chose, built, (Option.some.inj made).symm⟩

/-- The linked code runs the rows of the definition at an instance's index, at
its entry and at its continuation. -/
theorem linkedRows {code : LinkedCode P} {i : Nat} {d : Definition (CallPoint P)}
    (h : code.definitions[i]? = some d) (a : ActId) :
    Code.rowAt code (.enter i) a = d.first a ∧
      ∀ row, d.after = some row → Code.rowAt code (.resume i) a = row a := by
  constructor
  · exact congrArg (fun o : Option (Definition (CallPoint P)) => match o with
      | some d => d.first a
      | none => .outside "unknown prelude entry") h
  · intro row after
    have next : code.definitions[i]?.bind (·.after) = some row := by simp [h, after]
    exact congrArg (fun o : Option (ActId → Row (CallPoint P)) => match o with
      | some row => row a
      | none => .outside "unknown prelude continuation") next

private theorem linked_stays {inv : Inventory} {inputs : Inputs} {start : P} {apps : List Application}
    {source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P)} {code : LinkedCode P}
    (h : LinkedCode.ofInstances inv inputs start apps source = some code) :
    ∀ i d, code.definitions[i]? = some d → Stays d d.fn (CallPoint.enter i) (CallPoint.resume i) := by
  intro i d hd
  obtain ⟨_, selected, d', _, _, built, rfl⟩ := linkedDefinition h hd
  have s := supply_stays built
  exact ⟨rfl, s.at_, by rw [show d'.fn.boundary = selected.fn.boundary by rw [s.same]]; exact s.results,
    s.first, s.after⟩

/-- Control at the points used to build a definition, including the
evidence that a continuing row has a second phase. -/
theorem supply_control {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause}
    {types : List Ty} {consts : List CArg} {entry next : P} {d : Definition P}
    (built : supply tc inputs fn types consts entry next = some d)
    {a : ActId} {row : ActId → Row P} (which : row = d.first ∨ d.after = some row)
    {reach : StrandReach} {s t : Store} {events : List RowEvent} {ctl : Control P}
    (ran : execRow reach (row a) s [] = .ok t events ctl) :
    (PrivateControl a next ctl ∧ d.after.isSome = true) ∨ ∃ v, ctl = .ret [v] := by
  have stays := supply_stays built
  rcases which with rfl | after
  · exact (stays.first a).exec ran
  · exact ((stays.after row after a).exec ran).imp_left fun h => ⟨h.1, by rw [after]; rfl⟩

/-- On both the entry and the resume row of the selected instance,
control effects use private bindings until the result is delivered. -/
theorem linked_control {inv : Inventory} {inputs : Inputs} {start : P} {apps : List Application}
    {source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P)} {code : LinkedCode P}
    (linked : LinkedCode.ofInstances inv inputs start apps source = some code)
    {i : Nat} {d : Definition (CallPoint P)} (found : code.definitions[i]? = some d)
    {a : ActId} {row : ActId → Row (CallPoint P)} (which : row = d.first ∨ d.after = some row)
    {reach : StrandReach} {s t : Store} {events : List RowEvent} {ctl : Control (CallPoint P)}
    (ran : execRow reach (row a) s [] = .ok t events ctl) :
    PrivateControl a (.resume i) ctl ∨ ∃ v, ctl = .ret [v] := by
  obtain ⟨_, _, _, _, _, built, rfl⟩ := linkedDefinition linked found
  exact (supply_control built which ran).imp_left And.left

theorem linkedEntriesConfined : LinkedEntriesConfined := by
  intro P inv inputs start apps source code src val linked
  have stays := linked_stays linked
  constructor
  · intro pt h
    cases pt with
    | source => exact (h rfl).elim
    | _ => rfl
  intro name f found _ _
  have declared : ∃ d ∈ code.definitions, d.fn = f ∧ d.fn.name = name := by
    have named := List.find?_some found
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    exact ⟨d, hd, rfl, eq_of_beq named⟩
  constructor
  · intro e he
    change (match code.definitions.find? (·.fn.name == name) with
      | some d => some d.entry
      | none => (src.entry name).map CallPoint.source) = some e at he
    split at he
    next d hd =>
      cases he
      obtain ⟨i, hi, at_⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hd)
      have at_ : code.definitions[i]? = some d := by rw [List.getElem?_eq_getElem hi, at_]
      rw [(stays i d at_).at_]
      change code.definitions[i]?.map (·.fn.name) = some name
      have named := List.find?_some hd
      rw [at_, Option.map_some, eq_of_beq named]
    next none =>
      obtain ⟨d, hd, _, named⟩ := declared
      exact absurd (beq_iff_eq.mpr named) (List.find?_eq_none.mp none d hd)
  intro pt act owned
  have results : f.boundary.results.length = 1 := by
    obtain ⟨d, hd, rfl, _⟩ := declared
    obtain ⟨i, hi, at_⟩ := List.mem_iff_getElem.mp hd
    exact (stays i d (by rw [List.getElem?_eq_getElem hi, at_])).results
  have close : ∀ (i : Nat) (d : Definition (CallPoint P)) (cont : Prop) (row : Row (CallPoint P)),
      code.definitions[i]? = some d → d.fn.name = name → (cont → d.after.isSome = true) →
      Fine (Ends (.resume i) cont act) row →
      RowEnds (fun ctl =>
        (ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧
          ∀ n ∈ ctl.continuations, (code.realization src val).supplied n = some name) ∨
        ∃ rs : List Owned, ctl = .ret rs ∧ rs.length = f.boundary.results.length)
        (fun why => ¬ L6Stuck why) row := by
    intro i d cont row at_ named has h
    refine RowEnds.weaken ?_ h
    rintro c (⟨privateCtl, k⟩ | ⟨v, rfl⟩)
    · have facts : ownedByNoKind c ∧ c.memberEntries = [] ∧ c.continuations = [.resume i] := by
        cases privateCtl <;> exact ⟨trivial, rfl, rfl⟩
      refine .inl ⟨facts.1, facts.2.1, fun n hn => ?_⟩
      rw [facts.2.2] at hn
      obtain rfl := List.mem_singleton.mp hn
      obtain ⟨row, hr⟩ := Option.isSome_iff_exists.mp (has k)
      change (code.definitions[i]?.bind fun d => d.after.map fun _ => d.fn.name) = some name
      rw [at_, Option.bind_some, hr, Option.map_some, named]
    · exact .inr ⟨[v], rfl, results.symm⟩
  cases pt with
  | source => cases owned
  | enter i =>
    obtain ⟨d, at_, named⟩ := Option.map_eq_some_iff.mp owned
    change RowEnds _ _ (match code.definitions[i]? with
      | some d => d.first act
      | none => .outside "unknown prelude entry")
    rw [at_]
    exact close i d _ _ at_ named id ((stays i d at_).first act)
  | resume i =>
    obtain ⟨d, at_, more⟩ := Option.bind_eq_some_iff.mp owned
    obtain ⟨row, hr, named⟩ := Option.map_eq_some_iff.mp more
    change RowEnds _ _ (match code.definitions[i]?.bind (·.after) with
      | some row => row act
      | none => .outside "unknown prelude continuation")
    rw [at_, Option.bind_some, hr]
    exact close i d True _ at_ named (fun _ => by rw [hr]; rfl) ((stays i d at_).after row hr act)

end Kernel.Prelude
