module

public import Whitefoot.Prelude.Statements
public import Whitefoot.Prelude.LinkedSource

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

/-- The set of these controls without the point they go on at. In
particular, a well-defined atomic test is not a supplied action. -/
def SuppliedAction (a : ActId) : Control P → Prop
  | .create _ _ _ dest _ | .share _ dest _ | .input dest _ => dest = resultPlace a
  | .close handle dest _ => (∃ x, handle = Place.binding a x) ∧ dest = resultPlace a
  | .scopeExit _ work _ => ∀ p ∈ work, ∃ x, p.1 = Place.binding a x
  | _ => False

theorem PrivateControl.action {a : ActId} {next : P} {ctl : Control P} (h : PrivateControl a next ctl) :
    SuppliedAction a ctl ∧ ctl.memberEntries = [] ∧ ctl.continuations = [next] := by
  cases h with
  | create | share | input => exact ⟨rfl, rfl, rfl⟩
  | close => exact ⟨⟨⟨_, rfl⟩, rfl⟩, rfl, rfl⟩
  | exit own => exact ⟨own, rfl, rfl⟩

theorem SuppliedAction.own {a : ActId} {ctl : Control P} (h : SuppliedAction a ctl) : ownedByNoKind ctl := by
  cases ctl <;> simp [SuppliedAction, ownedByNoKind] at h ⊢

/-- A supplied row returns a single value or uses a private control
with an existing continuation. -/
def Ends (next : P) (cont : Prop) (a : ActId) (ctl : Control P) : Prop :=
  (PrivateControl a next ctl ∧ cont) ∨ ∃ v, ctl = .ret [v]

abbrev Fine (ctl : Control P → Prop) (row : Row P) : Prop :=
  RowEnds ctl (fun why => ¬ L6Stuck why) row

/-- What an ending says about ownership and edges, without the form of the control. -/
theorem Ends.edges {next : P} {cont : Prop} {a : ActId} {ctl : Control P} (h : Ends next cont a ctl) :
    (SuppliedAction a ctl ∧ ctl.memberEntries = [] ∧ ∀ n ∈ ctl.continuations, n = next ∧ cont) ∨
      ∃ v, ctl = .ret [v] := by
  rcases h with ⟨privateCtl, more⟩ | ret
  · obtain ⟨own, members, only⟩ := privateCtl.action
    refine .inl ⟨own, members, fun n hn => ⟨?_, more⟩⟩
    rw [only] at hn
    exact List.mem_singleton.mp hn
  · exact .inr ret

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

private theorem fetchSlots_ends (ps : List (Place × Bool)) (k : List Owned → Row P)
    (h : ∀ vs, Fine ctl (k vs)) : Fine ctl (fetchSlots ps k) := by
  induction ps generalizing k with
  | nil => exact h []
  | cons x xs ih =>
    obtain ⟨q, take⟩ := x
    cases take <;> simp only [fetchSlots, Bool.false_eq_true, ↓reduceIte] <;> row_ends
    all_goals exact ih _ fun _ => h _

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

/-- Parameter accesses up to the start of the actual operation. Each
consumption changes the store for all later parameters. -/
inductive ArgumentSteps (tc : TypeCells Ty) (a : ActId) (reach : StrandReach) :
    Store → List (BoundaryParam Ty) → List Held → List RowEvent → Store → Prop where
  | nil {s} : ArgumentSteps tc a reach s [] [] [] s
  | cons {s t u : Store} {ps hs es h} {p : BoundaryParam Ty} {q : Place} {kind : AccessKind} :
      q = (Place.binding a p.name).redirectBy reach.redirect →
      s.get? q = some h →
      (if p.mode == .owned && !tc.copy p.type then kind = .consume ∧ s.put q none = some t
       else kind = .read ∧ t = s) →
      ArgumentSteps tc a reach t ps hs es u →
      ArgumentSteps tc a reach s (p :: ps) (h :: hs) (.access { kind, place := q } none :: es) u

theorem takeArgs_ran {tc : TypeCells Ty} {a : ActId} {reach : StrandReach}
    {s t : Store} {acc events : List RowEvent} {c : Control P}
    {ps : List (BoundaryParam Ty)} {k : List Held → Row P}
    (ran : execRow reach (takeArgs tc a ps k) s acc = .ok t events c) :
    ∃ hs es u, ArgumentSteps tc a reach s ps hs es u ∧
      execRow reach (k hs) u (acc ++ es) = .ok t events c := by
  induction ps generalizing s acc k with
  | nil => exact ⟨[], [], s, .nil, by simpa only [takeArgs, List.append_nil] using ran⟩
  | cons p ps ih =>
    simp only [takeArgs, takeArg] at ran
    split at ran
    · rename_i moves
      simp only [execRow] at ran
      split at ran
      · rename_i h s' _ got put
        obtain ⟨hs, es, u, steps, last⟩ := ih ran
        refine ⟨h :: hs, _, u, .cons (kind := .consume) rfl got ?_ steps, ?_⟩
        · rw [ite_eq_left moves]
          exact ⟨rfl, put⟩
        · simpa only [List.append_assoc, List.singleton_append, Bool.false_eq_true, ↓reduceIte] using last
      · cases ran
    · rename_i reads
      simp only [execRow] at ran
      split at ran
      · rename_i h _ got
        obtain ⟨hs, es, u, steps, last⟩ := ih ran
        refine ⟨h :: hs, _, u, .cons (kind := .read) rfl got ?_ steps, ?_⟩
        · rw [ite_eq_right reads]
          exact ⟨rfl, rfl⟩
        · simpa only [List.append_assoc, List.singleton_append] using last
      · cases ran

/-- The descriptor words a row reads first, from the store it starts in. -/
inductive WordReads (reach : StrandReach) (s : Store) :
    List Place → List Nat → List RowEvent → Prop where
  | nil : WordReads reach s [] [] []
  | cons {p : Place} {ps ns es} {n : Int} :
      s.get? (p.redirectBy reach.redirect) = some (.owned (.int 64 false n)) → 0 ≤ n ∧ n < 2^64 →
      WordReads reach s ps ns es →
      WordReads reach s (p :: ps) (n.toNat :: ns)
        (.access { kind := .read, place := p.redirectBy reach.redirect } none :: es)

/-- The slots a row takes its values from, in order. A consumed slot is
empty for all later ones. -/
inductive SlotReads (reach : StrandReach) :
    Store → List (Place × Bool) → List Owned → List RowEvent → Store → Prop where
  | nil {s} : SlotReads reach s [] [] [] s
  | cons {s t u : Store} {qs vs es v} {q p : Place} {take : Bool} {kind : AccessKind} :
      p = q.redirectBy reach.redirect → s.get? p = some (.owned v) →
      (if take then kind = .consume ∧ s.put p none = some t else kind = .read ∧ t = s) →
      SlotReads reach t qs vs es u →
      SlotReads reach s ((q, take) :: qs) (v :: vs) (.access { kind, place := p } none :: es) u

theorem lengths_ran {reach : StrandReach} {s t : Store} {acc events : List RowEvent}
    {c : Control P} {ps : List Place} {k : List Nat → Row P}
    (ran : execRow reach (lengths ps k) s acc = .ok t events c) :
    ∃ ns es, WordReads reach s ps ns es ∧ execRow reach (k ns) s (acc ++ es) = .ok t events c := by
  induction ps generalizing k acc with
  | nil => exact ⟨[], [], .nil, by simpa only [lengths, List.append_nil] using ran⟩
  | cons p ps ih =>
    simp only [lengths, execRow] at ran
    split at ran
    · split at ran
      · split at ran
        · rename_i range
          obtain ⟨ns, es, reads, rest⟩ := ih ran
          exact ⟨_, _, .cons (by assumption) range reads,
            by simpa only [List.append_assoc, List.singleton_append] using rest⟩
        · simp [execRow] at ran
      · simp [execRow] at ran
    · cases ran

theorem fetchSlots_ran {reach : StrandReach} {s t : Store} {acc events : List RowEvent}
    {c : Control P} {ps : List (Place × Bool)} {k : List Owned → Row P}
    (ran : execRow reach (fetchSlots ps k) s acc = .ok t events c) :
    ∃ vs es u, SlotReads reach s ps vs es u ∧ execRow reach (k vs) u (acc ++ es) = .ok t events c := by
  induction ps generalizing s k acc with
  | nil => exact ⟨[], [], s, .nil, by simpa only [fetchSlots, List.append_nil] using ran⟩
  | cons x xs ih =>
    obtain ⟨q, take⟩ := x
    cases take with
    | false =>
      simp only [fetchSlots, Bool.false_eq_true, ↓reduceIte, execRow] at ran
      split at ran
      · rename_i h _ got
        cases h with
        | owned v =>
          obtain ⟨vs, es, u, steps, rest⟩ := ih ran
          exact ⟨v :: vs, _, u, .cons (kind := .read) rfl got (by simp) steps,
            by simpa only [List.append_assoc, List.singleton_append] using rest⟩
        | ref => simp [execRow] at ran
        | range => simp [execRow] at ran
      · cases ran
    | true =>
      simp only [fetchSlots, ↓reduceIte, execRow] at ran
      split at ran
      · rename_i h _ _ got put
        cases h with
        | owned v =>
          obtain ⟨vs, es, u, steps, rest⟩ := ih ran
          exact ⟨v :: vs, _, u, .cons (kind := .consume) rfl got (by simpa using put) steps,
            by simpa only [List.append_assoc, List.singleton_append, Bool.false_eq_true, ↓reduceIte] using rest⟩
        | ref => simp [execRow] at ran
        | range => simp [execRow] at ran
      · cases ran

/-- Whether a row can take an operand as it is held: no operation takes a
range. -/
def _root_.Kernel.Held.operand : Held → Bool
  | .range .. => false
  | _ => true

private theorem mapM_operands {f : Held → Option Owned} (ok : ∀ h v, f h = some v → h.operand = true) :
    ∀ {hs : List Held} {vs : List Owned}, hs.mapM f = some vs → hs.all Held.operand = true := by
  intro hs
  induction hs with
  | nil => exact fun _ => rfl
  | cons h hs ih =>
    intro vs eq
    rw [List.mapM_cons] at eq
    obtain ⟨v, head, eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_, tail, _⟩ := Option.bind_eq_some_iff.mp eq
    simp [List.all_cons, ok h v head, ih tail]

/-- A row with an edit has each operand as a value or as a window's place. -/
theorem windowEdit_operands {row : WindowRow} {tys : List Ty} {hs : List Held} {words : List Nat}
    {edit : WindowEdit} (edited : windowEdit row tys hs words = some edit) : hs.all Held.operand = true := by
  unfold windowEdit at edited
  split at edited
  all_goals first
    | (cases edited; done)
    | rfl
    | (obtain ⟨_, got, _⟩ := Option.bind_eq_some_iff.mp edited
       have tail := mapM_operands (fun h v eq => by cases h <;> first | rfl | cases eq) got
       simp [Held.operand, tail])

/-- Operands that each are in the store are in it together. -/
theorem operands_stored {σ : StateSetting} {entry : Store} {params : List (RootEntry σ.toRelSetting)}
    (each : ∀ e ∈ params, ∃ o, storeOperand σ entry e = some o) :
    ∃ os, params.mapM (storeOperand σ entry) = some os := by
  induction params with
  | nil => exact ⟨[], rfl⟩
  | cons e ps ih =>
    obtain ⟨o, one⟩ := each e (List.mem_cons_self ..)
    obtain ⟨os, rest⟩ := ih fun x hx => each x (List.mem_cons_of_mem _ hx)
    refine ⟨o :: os, ?_⟩
    rw [List.mapM_cons, one, rest]
    rfl

/-- Only clear stages releases, of the values it took from the slots. Other
non-consuming rows return the edit's own result in the same step. -/
def WindowExit (tc : TypeCells Ty) (a : ActId) (tys : List Ty) (row : WindowRow)
    (vs : List Owned) (result : Owned) (next : P) (ctl : Control P) : Prop :=
  if row.op == .clear then
    let owners := clearedOwners (vs.filter Owned.releaseWork)
    ∃ elem, tys.head?.bind winElem = some elem ∧
      ctl = .scopeExit (owners.map (·.1))
        (owners.map fun x => (Place.binding a x.1, releaseWalk tc elem)) next
  else ctl = .ret [result]

/-- What the row of a non-consuming operation did from the store `s`, whose
operands are `args`: it read the descriptor `words`, found the `edit`, took the
values `vs` from its slots, which left the store `u`, and executed the edit's
`writes` before its exit. That the edit is what the operation table's evaluator
gives is a fact of each operation, and no part of this (#2379). -/
structure WindowRun (tc : TypeCells Ty) (row : WindowRow) (tys : List Ty) (a : ActId) (args : List Held)
    (next : P) (reach : StrandReach) (s : Store) (acc : List RowEvent) (t : Store) (events : List RowEvent)
    (c : Control P) (words : List Nat) (edit : WindowEdit) (vs : List Owned) (writes : List (Place × Owned))
    (result : Owned) (u : Store) (es fs : List RowEvent) : Prop where
  reads : WordReads reach s (descriptorPlaces row.op args) words es
  edited : windowEdit row tys args words = some edit
  slots : SlotReads reach s edit.inputs vs fs u
  finished : edit.finish vs = some (writes, result)
  rest : execRow reach (windowWrites tc row tys a vs writes result next) u ((acc ++ es) ++ fs) = .ok t events c
  exit : WindowExit tc a tys row vs result next c

theorem window_ran {tc : TypeCells Ty} {row : WindowRow} {tys : List Ty}
    {a : ActId} {args : List Held} {next : P} {reach : StrandReach}
    {s t : Store} {acc events : List RowEvent} {c : Control P}
    (ran : execRow reach (window tc row tys a args next) s acc = .ok t events c) :
    ∃ words edit vs writes result u es fs,
      WindowRun tc row tys a args next reach s acc t events c words edit vs writes result u es fs := by
  unfold window at ran
  obtain ⟨words, es, reads, rest⟩ := lengths_ran ran
  split at rest
  · cases rest
  · rename_i edit edited
    obtain ⟨vs, fs, u, slots, rest⟩ := fetchSlots_ran rest
    split at rest
    · cases rest
    · rename_i writes result finished
      refine ⟨words, edit, vs, writes, result, u, es, fs, reads, edited, slots, finished, rest, ?_⟩
      simp only [windowWrites] at rest
      refine RowEnds.exec (foldr_ends (ctl := WindowExit tc a tys row vs result next)
        (fun _ _ h => .write _ _ _ h) ?_ _) rest
      unfold WindowExit
      split
      · split
        · rename_i elem found
          unfold clearExit
          exact foldr_ends (fun _ _ h => .write _ _ _ h) (.finish _ ⟨elem, found, rfl⟩) _
        · row_ends
      · exact .finish _ rfl

/-- Freeing consumes the owner through the scope exit. The evaluator
already succeeded on the value read before that exit. -/
theorem freeEmpty_evaluated {tc : TypeCells Ty} {ty : Ty} {a : ActId} {x : String}
    {next : P} {reach : StrandReach} {s t : Store} {acc events : List RowEvent} {c : Control P}
    (ran : execRow reach (freeEmpty tc ty a x next) s acc = .ok t events c) :
    ∃ v, s.get? ((Place.binding a x).redirectBy reach.redirect) = some (.owned v) ∧
      winFreeEmpty.eval Layouts.machine [ty] [v] = some { windows := [], result := .unit } ∧
      t = s ∧ c = .scopeExit [x] [(Place.binding a x, releaseWalk tc ty)] next := by
  simp only [freeEmpty, execRow] at ran
  split at ran
  · rename_i h _ held
    cases h with
    | owned v =>
      dsimp only at ran
      by_cases ok : (winFreeEmpty.eval Layouts.machine [ty] [v]).isSome = true
      · rw [ite_eq_left ok] at ran
        cases ran
        refine ⟨v, held, ?_, rfl, rfl⟩
        obtain ⟨out, evaluated⟩ := Option.isSome_iff_exists.mp ok
        have shape : out = { windows := [], result := .unit } := by
          change (freeEmptyView Layouts.machine ty v).bind
            (fun view => if view.len == 0 then some { windows := [], result := .unit } else none) =
              some out at evaluated
          obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.mp evaluated
          split at got
          · exact (Option.some.inj got).symm
          · cases got
        exact evaluated.trans (congrArg some shape)
      · rw [ite_eq_right ok] at ran
        cases ran
    | ref => cases ran
    | range => cases ran
  · cases ran

/-! ## The operations -/

/-- Object actions record the declaration before the linker renames it.
The constructor walk is the one for the selected parameter. -/
def ObjectOrigin (tc : TypeCells Ty) (fn : Fn Ty RelClause) : Control P → Prop
  | .create kind walk .. =>
    fn.name = "decision_cell_new" ∨
    ∃ p, fn.boundary.params = [p] ∧ walk = releaseWalk tc p.type ∧
      objectOp fn.name walk = some (.create kind walk)
  | .share .. => ∃ p, fn.boundary.params = [p] ∧
      objectOp fn.name (releaseWalk tc p.type) = some .share
  | .close .. => fn.name = "shared_close" ∧ ∃ p, fn.boundary.params = [p]
  | _ => True

private def EntryEnds (tc : TypeCells Ty) (fn : Fn Ty RelClause)
    (next : P) (cont : Prop) (a : ActId) (ctl : Control P) : Prop :=
  (PrivateControl a next ctl ∧ cont ∧ ObjectOrigin tc fn ctl) ∨ ∃ v, ctl = .ret [v]

section operations
variable {cells : TypeCells Ty} {decl : Fn Ty RelClause}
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

private theorem objectOp_ends (hc : cont) {p : BoundaryParam Ty}
    (params : decl.boundary.params = [p]) (op : ObjectOp)
    (lookup : objectOp decl.name (releaseWalk cells p.type) = some op) (h : Held) (a : ActId) :
    Fine (EntryEnds cells decl next cont a) (op.apply h (resultPlace a) next) := by
  cases op with
  | create kind walk =>
    have same := objectOp_create lookup
    subst walk
    cases h with
    | owned => exact .finish _ (.inl ⟨.create, hc, Or.inr ⟨p, params, rfl, lookup⟩⟩)
    | ref | range => row_ends
  | share =>
    cases h with
    | ref =>
      unfold ObjectOp.apply
      refine .read _ _ fun _ => ?_
      split
      · exact .finish _ (.inl ⟨.share, hc, p, params, lookup⟩)
      · row_ends
    | owned | range => row_ends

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
    Fine (EntryEnds cells decl next cont act) (.finish (.scopeExit ends work next)) :=
  .finish _ (.inl ⟨.exit own, hc, trivial⟩)

private theorem single_exit (hc : cont) (ends : List String) (x : String) (walk : Owned → List ObjId) :
    Fine (EntryEnds cells decl next cont act) (.finish (.scopeExit ends [(Place.binding act x, walk)] next)) := by
  apply exit_ends hc
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨x, rfl⟩

private theorem clearMap_ends (hc : cont) (a : ActId) (m : Held) (walk : Owned → List ObjId) :
    Fine (EntryEnds cells decl next cont a) (clearMap a m walk next) := by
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
    Fine (EntryEnds cells decl next cont a) (clearExit a walk vs next) := by
  unfold clearExit
  refine foldr_ends (fun _ _ h => .write _ _ _ h) (exit_ends hc _ _ ?_) _
  intro p hp
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨x.1, rfl⟩

private theorem window_ends (tc : TypeCells Ty) (row : WindowRow) (tys : List Ty) (a : ActId) (args : List Held)
    (hc : (row.op == .clear) = true → cont) : Fine (EntryEnds cells decl next cont a) (window tc row tys a args next) := by
  unfold window
  refine lengths_ends _ _ fun words => ?_
  split
  · row_ends
  · refine fetchSlots_ends _ _ fun vs => ?_
    split
    · row_ends
    · unfold windowWrites
      refine foldr_ends (fun _ _ h => .write _ _ _ h) ?_ _
      split
      next clear =>
        split
        · exact clearExit_ends (hc clear) _ _ _
        · row_ends
      · exact .finish _ (.inr ⟨_, rfl⟩)

private theorem freeEmpty_ends (hc : cont) (tc : TypeCells Ty) (t : Ty) (a : ActId) (x : String) :
    Fine (EntryEnds cells decl next cont a) (freeEmpty tc t a x next) := by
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
  after : ∀ row, d.after = some row → ∀ a, Fine (Ends next False a) (row a)

private structure Classified (tc : TypeCells Ty) (d : Definition P)
    (fn : Fn Ty RelClause) (entry next : P) : Prop where
  same : d.fn = fn
  at_ : d.entry = entry
  results : fn.boundary.results.length = 1
  first : ∀ a, Fine (EntryEnds tc fn next (d.after.isSome = true) a) (d.first a)
  after : ∀ row, d.after = some row → ∀ a, Fine (Ends next False a) (row a)

private theorem object_stays {tc : TypeCells Ty} {fn : Fn Ty RelClause} (one : fn.boundary.results.length = 1)
    {p : BoundaryParam Ty} (params : fn.boundary.params = [p]) {op : ObjectOp}
    (lookup : objectOp fn.name (releaseWalk tc p.type) = some op) (entry next : P) : Classified tc (objectDefinition tc fn p op entry next) fn entry next := by
  refine ⟨rfl, rfl, one, fun a => ?_, fun row h a => ?_⟩
  · unfold objectDefinition
    exact takeArg_ends _ _ _ _ fun _ => objectOp_ends rfl params _ lookup _ _
  · cases h
    exact takeResult_ends a

private theorem once_stays {tc : TypeCells Ty} {fn : Fn Ty RelClause} (one : fn.boundary.results.length = 1)
    {row : List Held → Row P} (entry next : P) (h : ∀ a hs, Fine (Ends next False a) (row hs)) :
    Classified tc { fn, entry, first := fun a => takeArgs tc a fn.boundary.params row } fn entry next :=
  ⟨rfl, rfl, one, fun a => takeArgs_ends _ _ _ _ fun hs => RowEnds.weaken (by
      rintro c (⟨_, z⟩ | r)
      · exact z.elim
      · exact .inr r) (h a hs), fun _ h => nomatch h⟩

private theorem two_stays {tc : TypeCells Ty} (windowOp : Option WinOp) {fn : Fn Ty RelClause} (one : fn.boundary.results.length = 1)
    {first after : ActId → Row P} (entry next : P) (h : ∀ a, Fine (EntryEnds tc fn next True a) (first a))
    (k : ∀ a, Fine (Ends next False a) (after a)) :
    Classified tc { fn, entry, first, after := some after, windowOp } fn entry next :=
  ⟨rfl, rfl, one, fun a => RowEnds.weaken (by
      rintro c (⟨x, _, origin⟩ | r)
      · exact .inl ⟨x, rfl, origin⟩
      · exact .inr r) (h a), fun _ h => by cases h; exact k⟩

private theorem leave_ends {next : P} (a : ActId) : Fine (Ends next False a) (ret .unit) := ret_ends _

private theorem object_supply {tc : TypeCells Ty} {fn : Fn Ty RelClause} {p : BoundaryParam Ty} {entry next : P}
    {d : Definition P} (one : fn.boundary.results.length = 1)
    (params : fn.boundary.params = [p])
    (h : supplyObject tc fn p entry next = some d) : Classified tc d fn entry next := by
  unfold supplyObject at h
  dsimp only at h
  split at h
  · obtain rfl := Option.some.inj h
    exact object_stays one params (by assumption) _ _
  split at h
  · rename_i close
    obtain rfl := Option.some.inj h
    exact two_stays none one _ _ (fun _ => .write _ _ _
      (.finish _ (.inl ⟨.close, trivial, eq_of_beq close, p, params⟩))) takeResult_ends
  split at h
  · obtain rfl := Option.some.inj h
    exact two_stays none one _ _ (fun _ => single_exit trivial _ _ _) leave_ends
  split at h
  · obtain rfl := Option.some.inj h
    exact two_stays none one _ _ (fun _ => .read _ _ fun _ => clearMap_ends trivial _ _ _) leave_ends
  · cases h

private theorem window_supply {tc : TypeCells Ty} {fn : Fn Ty RelClause} {types : List Ty} {row : WindowRow}
    {entry next : P} {d : Definition P} (one : fn.boundary.results.length = 1)
    (h : supplyWindow tc fn types row entry next = some d) : Classified tc d fn entry next := by
  unfold supplyWindow at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · obtain rfl := Option.some.inj h
        exact two_stays (some row.op) one _ _ (fun _ => freeEmpty_ends trivial _ _ _ _) leave_ends
      · cases h
    · split at h
      · obtain rfl := Option.some.inj h
        exact two_stays (some row.op) one _ _ (fun _ => takeArgs_ends _ _ _ _ fun _ => window_ends _ _ _ _ _ fun _ => trivial)
          leave_ends
      · rename_i other
        obtain rfl := Option.some.inj h
        exact ⟨rfl, rfl, one, fun _ => takeArgs_ends _ _ _ _ fun _ =>
          window_ends _ _ _ _ _ fun clear => absurd clear other, fun _ h => nomatch h⟩
  · cases h

private theorem named_supply {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause} {entry next : P}
    {d : Definition P} (one : fn.boundary.results.length = 1)
    (h : supplyNamed tc inputs fn entry next = some d) : Classified tc d fn entry next := by
  have claimed : ∀ v : Option Owned, Classified tc (once tc fn entry fun
      | [h] => decision h v
      | _ => .outside "decision argument count") fn entry next := by
    intro v
    refine once_stays one _ _ fun _ hs => ?_
    split
    · exact decision_ends _ _
    · row_ends
  have scanned : Classified tc
      { fn, entry
        first := fun a => Row.finish (.input (resultPlace a) next)
        after := some fun a => Row.consume (resultPlace a) fun report =>
          takeArgs tc a fn.boundary.params fun args => withReport inputs fn.name args report } fn entry next :=
    two_stays none one _ _ (fun _ => .finish _ (.inl ⟨.input, trivial, trivial⟩))
      fun _ => .consume _ _ fun _ => takeArgs_ends _ _ _ _ fun _ => withReport_ends _ _ _ _
  unfold supplyNamed at h
  split at h
  · obtain rfl := Option.some.inj h
    refine once_stays one _ _ fun _ hs => ?_
    split
    · exact .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ (ret_ends _))
    · row_ends
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact two_stays none one _ _ (fun _ => .finish _ (.inl ⟨.create, trivial, Or.inl (by assumption)⟩)) takeResult_ends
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

private theorem classify_supply {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause} {types : List Ty}
    {consts : List CArg} {entry next : P} {d : Definition P}
    (h : supply tc inputs fn types consts entry next = some d) : Classified tc d fn entry next := by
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
      · exact object_supply one (by assumption) object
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

private theorem supply_stays {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause} {types : List Ty}
    {consts : List CArg} {entry next : P} {d : Definition P}
    (h : supply tc inputs fn types consts entry next = some d) : Stays d fn entry next := by
  have c := classify_supply h
  refine ⟨c.same, c.at_, c.results, fun a => RowEnds.weaken ?_ (c.first a), c.after⟩
  rintro ctl (⟨own, cont, _⟩ | ret)
  · exact .inl ⟨own, cont⟩
  · exact .inr ret

/-- Invert an entry without assuming the presence of a later step. -/
theorem supply_objectOrigin {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause}
    {types : List Ty} {consts : List CArg} {entry next : P} {d : Definition P}
    (built : supply tc inputs fn types consts entry next = some d)
    {a : ActId} {reach : StrandReach} {store out : Store} {acc events : List RowEvent} {ctl : Control P}
    (ran : execRow reach (d.first a) store acc = .ok out events ctl) :
    ObjectOrigin tc fn ctl := by
  rcases RowEnds.exec ((classify_supply built).first a) ran with ⟨_, _, origin⟩ | ⟨_, rfl⟩
  · exact origin
  · exact True.intro

private theorem noContinuation {ctl : Control P} (own : ownedByNoKind ctl)
    (edges : ∀ p ∈ ctl.continuations, False) : False := by
  cases ctl <;> simp [ownedByNoKind, Control.continuations] at own edges

/-- A supplied continuation finishes the invocation, even when it has
to consume a report and read the parameters before returning. -/
theorem supply_after_returns {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause}
    {types : List Ty} {consts : List CArg} {entry next : P} {d : Definition P}
    (built : supply tc inputs fn types consts entry next = some d)
    {row : ActId → Row P} (after : d.after = some row)
    {a : ActId} {reach : StrandReach} {store out : Store} {acc events : List RowEvent} {ctl : Control P}
    (ran : execRow reach (row a) store acc = .ok out events ctl) :
    ∃ value, ctl = .ret [value] := by
  rcases RowEnds.exec ((supply_stays built).after row after a) ran with ⟨_, impossible⟩ | returned
  · exact impossible.elim
  · exact returned

/-! ## Linking -/

theorem link_mapM_at {α β : Type} {g : α → Option β} : ∀ {xs : List α} {ys : List β},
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

/-- Invert a table lookup at its actual index, before renaming. -/
theorem linkDefinitions_at {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {enter resume : Nat → P} {defs : List (Definition P)}
    (h : linkDefinitions inv inputs apps enter resume = some defs)
    {i : Nat} {d : Definition P} (hd : defs[i]? = some d) :
    ∃ (app : Application) (selected : Specialization) (orig : Definition P),
      apps[i]? = some app ∧ specializationOf app.name app.types app.consts inv = some selected ∧
      supply { L3.actualCells inv L3.segmentsLengths with entryOrder := inputs.maps.releases }
        inputs selected.fn app.types selected.consts (enter i) (resume i) = some orig ∧
      d = { orig with fn := { orig.fn with name := app.id }, selected := some selected } := by
  unfold linkDefinitions at h
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨app, k⟩, at_, made⟩ := link_mapM_at linked i d hd
  rw [List.getElem?_zipIdx] at at_
  obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp at_
  have pos : k = i := by simpa using (congrArg Prod.snd eq).symm
  have index := found.trans (congrArg some (congrArg Prod.fst eq))
  subst pos
  obtain ⟨selected, chose, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨d', built, made⟩ := Option.bind_eq_some_iff.mp made
  exact ⟨app, selected, d', index, chose, built, (Option.some.inj made).symm⟩

/-- A successful link has one definition per request, including requests
that differ only in a type absent from the function boundary. -/
theorem linkDefinitions_length {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {enter resume : Nat → P} {defs : List (Definition P)}
    (h : linkDefinitions inv inputs apps enter resume = some defs) :
    defs.length = apps.length := by
  have count : ∀ (f : Application × Nat → Option (Definition P)) (xs : List (Application × Nat))
      (ys : List (Definition P)), xs.mapM f = some ys → ys.length = xs.length := by
    intro f xs
    induction xs with
    | nil =>
      intro ys eq
      cases Option.some.inj eq
      rfl
    | cons x xs ih =>
      intro ys eq
      rw [List.mapM_cons] at eq
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨zs, rest, eq⟩ := Option.bind_eq_some_iff.mp eq
      cases Option.some.inj eq
      exact congrArg Nat.succ (ih zs rest)
  unfold linkDefinitions at h
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp h
  simpa using count _ apps.zipIdx defs linked

/-- The execution inputs may change the rows and their release walks,
but not which declaration a given index executes or where it starts. -/
theorem linkDefinitions_same_instance {Q : Type} {inv : Inventory} {left right : Inputs} {apps : List Application}
    {enter resume : Nat → P} {start next : Nat → Q} {ds : List (Definition P)} {es : List (Definition Q)}
    (l : linkDefinitions inv left apps enter resume = some ds)
    (r : linkDefinitions inv right apps start next = some es)
    {i : Nat} {d : Definition P} (hd : ds[i]? = some d) :
    ∃ e, es[i]? = some e ∧ d.fn = e.fn ∧ d.selected = e.selected ∧
      d.entry = enter i ∧ e.entry = start i := by
  have bound : i < es.length := by
    rw [linkDefinitions_length r, ← linkDefinitions_length l]
    exact (List.getElem?_eq_some_iff.mp hd).1
  have he := List.getElem?_eq_getElem bound
  refine ⟨_, he, ?_⟩
  obtain ⟨app, sel, orig, ha, hs, built, rfl⟩ := linkDefinitions_at l hd
  obtain ⟨app', sel', orig', ha', hs', built', eq⟩ := linkDefinitions_at r he
  cases Option.some.inj (ha.symm.trans ha')
  cases Option.some.inj (hs.symm.trans hs')
  rw [eq]
  refine ⟨?_, rfl, (supply_stays built).at_, (supply_stays built').at_⟩
  show { orig.fn with name := app.id } = { orig'.fn with name := app.id }
  rw [(supply_stays built).same, (supply_stays built').same]

/-- The caller sees the same contracts, names and effects for any two
successful links of these applications, including across point types. -/
theorem sourceWithDefinitions_eq {Q : Type} {inv : Inventory} {left right : Inputs} {apps : List Application}
    {enter resume : Nat → P} {start next : Nat → Q} {ds : List (Definition P)} {es : List (Definition Q)}
    (l : linkDefinitions inv left apps enter resume = some ds)
    (r : linkDefinitions inv right apps start next = some es)
    (src : Source) (calls : List ((String × Nat) × CallName)) :
    sourceWithDefinitions ds src calls = sourceWithDefinitions es src calls := by
  unfold sourceWithDefinitions
  apply congrArg (fun bs => declarationSource bs src calls)
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map]
  cases hd : ds[i]? with
  | none =>
    have bound : es.length ≤ i := by
      rw [linkDefinitions_length r, ← linkDefinitions_length l]
      exact List.getElem?_eq_none_iff.mp hd
    rw [List.getElem?_eq_none bound]
    rfl
  | some d =>
    obtain ⟨e, he, fn, selected, _, _⟩ := linkDefinitions_same_instance l r hd
    simp [he, fn, selected]

theorem indexedTarget_entry {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} (linked : sourceDefinitions inv inputs apps = some defs)
    {i : Nat} {t : CallTarget}
    (resolved : targetAtIndex (executionCells inv inputs) apps (defs.map (·.fn)) i = some t) :
    ∃ app selected orig, apps[i]? = some app ∧
      specializationOf app.name app.types app.consts inv = some selected ∧
      supply (executionCells inv inputs) inputs selected.fn app.types selected.consts
        (suppliedPt i) (resumePt i) = some orig ∧
      t = suppliedTarget (executionCells inv inputs) app i { selected.fn with name := app.id } ∧
      t.kind = .supplied (suppliedPt i) ∧
      suppliedRow? defs (suppliedPt i) = some (t.name, orig.first) := by
  obtain ⟨app, fn, index, named, _, rfl⟩ := targetAtIndex_origin resolved
  rw [List.getElem?_map] at named
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp named
  obtain ⟨app', selected, orig, index', chosen, built, rfl⟩ := linkDefinitions_at linked hd
  cases Option.some.inj (index.symm.trans index')
  refine ⟨app, selected, orig, index, chosen, built, ?_, rfl, ?_⟩
  · change suppliedTarget _ _ _ { orig.fn with name := app.id } = _
    rw [(supply_stays built).same]
  · rw [suppliedRow?_entry, hd]
    rfl

/-- A resolved call at this token enters the first row of the selected
application. Retain the original declaration for object and operation
classification, even if several instances have the same boundary. -/
theorem sourceTarget_entry {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} (linked : sourceDefinitions inv inputs apps = some defs)
    {prm : RowParams} {calls : List ((String × Nat) × CallName)}
    {caller : String} {token i : Nat} (site : calls.lookup (caller, token) = some (.supplied i))
    {t : CallTarget} (resolved : (linkedParams prm (executionCells inv inputs) apps
      (defs.map (·.fn)) calls).target caller token = some t) :
    ∃ app selected orig, apps[i]? = some app ∧
      specializationOf app.name app.types app.consts inv = some selected ∧
      supply (executionCells inv inputs) inputs selected.fn app.types selected.consts
        (suppliedPt i) (resumePt i) = some orig ∧
      t = suppliedTarget (executionCells inv inputs) app i { selected.fn with name := app.id } ∧
      t.kind = .supplied (suppliedPt i) ∧
      suppliedRow? defs (suppliedPt i) = some (t.name, orig.first) := by
  simp only [linkedParams, site] at resolved
  exact indexedTarget_entry linked resolved

/-- From the address used by the source machine, recover the selected
declaration, the unrenamed definition and the exact phase of that row. -/
theorem sourceDefinition_at {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} (linked : sourceDefinitions inv inputs apps = some defs)
    {q : SourcePt} {name : String} {row : ActId → Row SourcePt}
    (found : suppliedRow? defs q = some (name, row)) :
    ∃ i app selected orig, apps[i]? = some app ∧
      specializationOf app.name app.types app.consts inv = some selected ∧
      supply (executionCells inv inputs) inputs selected.fn app.types selected.consts
        (suppliedPt i) (resumePt i) = some orig ∧
      defs[i]? = some { orig with fn := { orig.fn with name := app.id }, selected := some selected } ∧
      name = app.id ∧ orig.fn = selected.fn ∧ orig.entry = suppliedPt i ∧
      ((q = suppliedPt i ∧ orig.first = row) ∨ (q = resumePt i ∧ orig.after = some row)) := by
  obtain ⟨i, d, at_, named, phase⟩ := suppliedRow?_origin found
  obtain ⟨app, sel, orig, index, chosen, built, rfl⟩ := linkDefinitions_at linked at_
  have stays := supply_stays built
  exact ⟨i, app, sel, orig, index, chosen, built, at_, named.symm, stays.same, stays.at_, phase⟩

/-- No successful resume can create another object or enter another frame. -/
theorem sourceResume_returns {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} (linked : sourceDefinitions inv inputs apps = some defs)
    {i : Nat} {name : String} {row : ActId → Row SourcePt}
    (found : suppliedRow? defs (resumePt i) = some (name, row))
    {a : ActId} {reach : StrandReach} {store out : Store} {acc events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (row a) store acc = .ok out events ctl) :
    ∃ value, ctl = .ret [value] := by
  rw [suppliedRow?_resume] at found
  obtain ⟨d, at_, more⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨r, after, eq⟩ := Option.map_eq_some_iff.mp more
  cases eq
  obtain ⟨_, _, _, _, _, built, rfl⟩ := linkDefinitions_at linked at_
  exact supply_after_returns built after ran

/-- The boundary and entry belong to the indexed instance after renaming. -/
theorem sourceDefinition_boundary {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} (linked : sourceDefinitions inv inputs apps = some defs)
    {i : Nat} {d : Definition SourcePt} (found : defs[i]? = some d) :
    d.entry = suppliedPt i ∧ d.fn.boundary.results.length = 1 := by
  obtain ⟨_, sel, orig, _, _, built, rfl⟩ := linkDefinitions_at linked found
  have stays := supply_stays built
  refine ⟨stays.at_, ?_⟩
  change orig.fn.boundary.results.length = 1
  rw [stays.same]
  exact stays.results

/-- Both phases are classified on the actual row, including rows
reached via a member and stores containing a pending result. -/
theorem suppliedRow_action {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} (linked : sourceDefinitions inv inputs apps = some defs)
    {q : SourcePt} {name : String} {row : ActId → Row SourcePt}
    (found : suppliedRow? defs q = some (name, row))
    {a : ActId} {reach : StrandReach} {store out : Store} {acc events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (row a) store acc = .ok out events ctl) :
    SuppliedAction a ctl ∨ ∃ v, ctl = .ret [v] := by
  obtain ⟨_, _, _, _, _, _, built, _, _, _, _, phase⟩ := sourceDefinition_at linked found
  rcases phase with ⟨_, rfl⟩ | ⟨_, after⟩
  · rcases RowEnds.exec ((supply_stays built).first a) ran with ⟨privateCtl, _⟩ | ret
    · exact .inl privateCtl.action.1
    · exact .inr ret
  · exact .inr (supply_after_returns built after ran)

/-- Structural confinement also covers rows ending outside the
machine and the branches of a read that this store did not take. -/
theorem sourceRow_confined {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} (linked : sourceDefinitions inv inputs apps = some defs)
    {q : SourcePt} {name : String} {row : ActId → Row SourcePt}
    (found : suppliedRow? defs q = some (name, row)) (a : ActId) :
    RowEnds (fun ctl =>
      (ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧
        ∀ n ∈ ctl.continuations, (suppliedRow? defs n).map Prod.fst = some name) ∨
      ∃ rs : List Owned, ctl = .ret rs ∧ rs.length = 1)
      (fun why => ¬ L6Stuck why) (row a) := by
  obtain ⟨i, app, sel, orig, _, _, built, hd, rfl, _, _, phase⟩ := sourceDefinition_at linked found
  have ends : Fine (Ends (resumePt i) (orig.after.isSome = true) a) (row a) := by
    rcases phase with ⟨_, rfl⟩ | ⟨_, after⟩
    · exact (supply_stays built).first a
    · refine RowEnds.weaken ?_ ((supply_stays built).after row after a)
      rintro ctl (⟨_, impossible⟩ | ret)
      · exact impossible.elim
      · exact .inr ret
  refine RowEnds.weaken (fun ctl ending => ?_) ends
  rcases ending.edges with ⟨own, members, edges⟩ | ⟨v, rfl⟩
  · refine .inl ⟨own.own, members, fun n hn => ?_⟩
    obtain ⟨rfl, more⟩ := edges n hn
    obtain ⟨after, existsRow⟩ := Option.isSome_iff_exists.mp more
    rw [suppliedRow?_resume, hd]
    simp [existsRow]
  · exact .inr ⟨[v], rfl, rfl⟩

/-- Follow one actual row at a supplied address. Every continuation
belongs to this instance and has a row. A successful execution there
returns a single value, even with intervening pending work. -/
theorem linkedRow_control {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} (linked : sourceDefinitions inv inputs apps = some defs)
    {site : SourcePt → ActId → Row SourcePt} {q : SourcePt} {name : String}
    {row : ActId → Row SourcePt} (found : suppliedRow? defs q = some (name, row))
    {a : ActId} {reach : StrandReach} {store out : Store} {acc events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (linkedRow defs site q a) store acc = .ok out events ctl) :
    (∃ value, ctl = .ret [value]) ∨
      (ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧
        ∃ i after, q = suppliedPt i ∧ suppliedRow? defs (resumePt i) = some (name, after) ∧
          ∀ p ∈ ctl.continuations, p = resumePt i) := by
  rw [linkedRow_at found] at ran
  obtain ⟨i, app, sel, orig, _, _, built, hd, rfl, _, _, phase⟩ := sourceDefinition_at linked found
  rcases phase with ⟨rfl, rfl⟩ | ⟨rfl, after⟩
  · rcases (RowEnds.exec ((supply_stays built).first a) ran).edges with ⟨own, members, edges⟩ | ret
    · cases more : orig.after with
      | none =>
        exact (noContinuation own.own fun p hp => by
          have exists_ := (edges p hp).2
          simp [more] at exists_).elim
      | some after =>
        refine .inr ⟨own.own, members, i, after, rfl, ?_, fun p hp => (edges p hp).1⟩
        rw [suppliedRow?_resume, hd]
        simp [more]
    · exact .inl ret
  · exact .inl (supply_after_returns built after ran)

/-- Before the linker's rename the builder preserves the selected declaration. -/
theorem supply_declaration {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause} {types : List Ty}
    {consts : List CArg} {entry next : P} {d : Definition P}
    (built : supply tc inputs fn types consts entry next = some d) : d.fn = fn :=
  (supply_stays built).same

/-- Locate the unrenamed builder at the application index, retaining
the selected contract recorded by the linker. -/
theorem linkDefinitions_selected {defs : List (Definition P)}
    {enter resume : Nat → P} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    (linked : linkDefinitions inv inputs apps enter resume = some defs)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel) :
    ∃ orig, supply (executionCells inv inputs) inputs sel.fn app.types sel.consts
        (enter i) (resume i) = some orig ∧
      defs[i]? = some { orig with fn := { orig.fn with name := app.id }, selected := some sel } := by
  have bound : i < defs.length := by
    rw [linkDefinitions_length linked]
    exact (List.getElem?_eq_some_iff.mp index).1
  have hd := List.getElem?_eq_getElem bound
  obtain ⟨_, _, orig, at_, spec, built, eq⟩ := linkDefinitions_at linked hd
  cases Option.some.inj (at_.symm.trans index)
  cases Option.some.inj (spec.symm.trans chosen)
  exact ⟨orig, built, hd.trans (congrArg some eq)⟩

/-- Both point representations keep the original specialization alongside
the renamed function. The row builder alone has no selected contract. -/
theorem linkDefinitions_object {defs : List (Definition P)}
    {enter resume : Nat → P} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    {param : BoundaryParam Ty} {kind : ObjKind}
    (linked : linkDefinitions inv inputs apps enter resume = some defs)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (params : sel.fn.boundary.params = [param])
    (creator : objectOp sel.fn.name (releaseWalk (executionCells inv inputs) param.type) =
      some (.create kind (releaseWalk (executionCells inv inputs) param.type))) :
    defs[i]? = some { objectDefinition (executionCells inv inputs) { sel.fn with name := app.id }
      param (.create kind (releaseWalk (executionCells inv inputs) param.type)) (enter i) (resume i)
      with selected := some sel } := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  unfold supply at built
  split at built
  · simp only [params, supplyObject, creator] at built
    cases Option.some.inj built
    exact hd
  · cases built

/-- Recover the selected declaration and the row builder before the
linker renamed the definition. The index is the one in the call point. -/
theorem linkedDefinition {inv : Inventory} {inputs : Inputs} {start : P} {apps : List Application}
    {source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P)} {code : LinkedCode P}
    {indirect : P → Bool} (h : LinkedCode.ofInstances inv inputs start apps source indirect = some code)
    {i : Nat} {d : Definition (CallPoint P)} (hd : code.definitions[i]? = some d) :
    ∃ (app : Application) (selected : Specialization) (orig : Definition (CallPoint P)),
      apps[i]? = some app ∧ specializationOf app.name app.types app.consts inv = some selected ∧
      supply { L3.actualCells inv L3.segmentsLengths with entryOrder := inputs.maps.releases }
        inputs selected.fn app.types selected.consts (.enter i) (.resume i) = some orig ∧
      d = { orig with fn := { orig.fn with name := app.id }, selected := some selected } := by
  unfold LinkedCode.ofInstances at h
  obtain ⟨_, linked, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  exact linkDefinitions_at linked hd

/-- The installed constructor on the call-point machine, with the
same specialization as on the source-point machine. -/
theorem linkedObjectDefinition {inv : Inventory} {inputs : Inputs} {start : P} {apps : List Application}
    {source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P)} {code : LinkedCode P}
    {i : Nat} {app : Application} {sel : Specialization} {param : BoundaryParam Ty} {kind : ObjKind}
    (linked : LinkedCode.ofInstances inv inputs start apps source = some code)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (params : sel.fn.boundary.params = [param])
    (creator : objectOp sel.fn.name (releaseWalk (executionCells inv inputs) param.type) =
      some (.create kind (releaseWalk (executionCells inv inputs) param.type))) :
    code.definitions[i]? = some { objectDefinition (executionCells inv inputs) { sel.fn with name := app.id }
      param (.create kind (releaseWalk (executionCells inv inputs) param.type)) (.enter i) (.resume i)
      with selected := some sel } := by
  unfold LinkedCode.ofInstances at linked
  obtain ⟨_, table, linked⟩ := Option.bind_eq_some_iff.mp linked
  cases Option.some.inj linked
  exact linkDefinitions_object table index chosen params creator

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
    {indirect : P → Bool} (h : LinkedCode.ofInstances inv inputs start apps source indirect = some code) :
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

theorem linkedEntriesConfined : LinkedEntriesConfined := by
  intro P inv inputs start apps source indirect code src val linked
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
    exact close i d False _ at_ named False.elim ((stays i d at_).after row hr act)

end Kernel.Prelude
