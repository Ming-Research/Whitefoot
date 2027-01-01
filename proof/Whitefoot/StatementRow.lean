module

public import Whitefoot.RowFollows
public import Whitefoot.Forward

/-!
# The accesses of a statement's row (GRAM-13)

A statement's row evaluates its expressions and places, and besides these it
accesses what it selects, and bindings that it makes or that the statement
declares. So where `P` admits what each expression evaluates (`ExprTells`), each
place that the row selects (`PlaceTells`) and each such binding (`Touched`), it
admits every access of the row (`StmtTells.row`). No form of statement asks more
than the parts that its row has.

The values of a row are read before it writes, but for a binding of its own. So
what the reading of a place needs of the store is asked only of stores that the
row has until it writes.
-/

@[expose] public section


namespace Kernel.RowRuns

/-! ## What the parts of a statement tell -/

section Parts

variable (Q : Type) (I : Store → Prop) (N : Place → Place) (V : Held → Held) (P : Act → Prop)
  (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)

/-- The evaluation of the atom makes only accesses `P` admits. -/
def AtomTells (a : Tree) : Prop :=
  ∀ (k : Held → Row Q) (s : Store), (∀ h t, Follows I N V P (k h) t Ended) →
    Follows I N V P (withAtom prm src act scope fuel a k) s Ended

/-- So does the selection of the place, and `P` admits a read of it, and where
`w` says so a write, whatever the store holds by then. -/
def PlaceTells (w : Bool) (q : Tree) : Prop :=
  ∀ (k : KeyedPlace → Row Q) (s : Store),
    (∀ kp t, (∀ b u, (b = true → w = true) → P ⟨b, kp.place, u⟩) → Follows I N V P (k kp) t Ended) →
    Follows I N V P (withPlace prm src act scope fuel q k) s Ended

/-- So does the evaluation of the expression, and that of each of its operands
where it is a call. A call that makes an object reads its argument's referent. -/
structure ExprTells (e : Tree) : Prop where
  value : ∀ (k : Held → Row Q) (s : Store), (∀ h t, Follows I N V P (k h) t Ended) →
    Follows I N V P (withExpr prm src act scope fuel e k) s Ended
  args : ∀ a ∈ operandsOf e, AtomTells Q I N V P prm src act scope fuel a
  object : ∀ r, objectOf prm src e = some r → ∀ x, P x

end Parts

/-- An expression that the row of a statement evaluates, by where the statement
has it. -/
inductive RowExpr (s : Tree) : Tree → Prop
  | own {e : Tree} {k : String} (kind : s.prod = k) (live : k ≠ "invariant_stmt")
      (is : s.kids.find? (·.prod == "expr") = some e) : RowExpr s e
  | value {v e : Tree} (form : valueForm? s = some v) (is : v.kids.find? (·.prod == "expr") = some e) : RowExpr s e
  | right {r e : Tree} (kind : s.prod = "let_stmt") (rhs : s.kids.find? (·.prod == "ordinary_let_rhs") = some r)
      (is : r.kids.find? (·.prod == "expr") = some e) : RowExpr s e
  | tried {r e : Tree} (kind : s.prod = "let_stmt") (rhs : s.kids.find? (·.prod == "propagate_let_rhs") = some r)
      (is : r.kids.find? (·.prod == "expr") = some e) : RowExpr s e
  | call {c : Tree} (kind : s.prod = "let_stmt") (is : s.kids.find? (·.prod == "call") = some c) : RowExpr s (.node "expr" [c])
  | alone {c : Tree} {rest : List Tree} (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest) :
      RowExpr s (.node "expr" [c])
  | listed {e : Tree} (kind : s.prod = "return_stmt") (mem : e ∈ s.kids.filter (·.prod == "expr")) : RowExpr s e

/-- A binding that the row of the statement accesses for itself and that the
statement's own scope makes: a temporary, or one of a block the statement nests. -/
inductive Kept (s : Tree) (pos : SPos) : String → Prop
  | displaced : Kept s pos displacedName
  | hidden (x : String) : Kept s pos (hiddenName x pos)
  | listed (i : Nat) : Kept s pos s!"#list{i}"
  | arm {k : Nat} {a : Tree} {fld b : String} (at_ : (armsOf s)[k]? = some a) (mem : (fld, b) ∈ armBinders a) :
      Kept s pos (binderName b (pos ++ [k]))
  | counter (kind : s.prod = "for_stmt") : Kept s pos (binderName ((bindsIn s 0).headD "") (pos ++ [0]))
  | atomic {t : String × Tree} (mem : t ∈ atomicTargets s) : Kept s pos (binderName t.1 (pos ++ [0]))

/-- A binding that the row of the statement accesses for itself: one that it
keeps, or one that the statement declares or delivers to. -/
inductive Touched (body : List Tree) (s : Tree) (pos : SPos) : String → Prop
  | kept {y : String} (is : Kept s pos y) : Touched body s pos y
  | binder (kind : s.prod = "let_stmt") :
      Touched body s pos (binderName (match s.kids with | _ :: .leaf t :: _ => t.text | _ => "") pos)
  | after {x : String} (mem : x ∈ bindsAfter s) : Touched body s pos (binderName x pos)
  | field {fl fb c : Tree} {fld b : Tok} (kind : s.prod = "let_stmt") (form : ∃ z, formOf s = some z)
      (found : s.kids.find? (·.prod == "fieldbind_list") = some fl)
      (mem : fb ∈ fl.kids) (kids : fb.kids = [.leaf fld, c, .leaf b]) : Touched body s pos (binderName b.text pos)
  | given {q : SPos} {x : String} (kind : s.prod = "give_stmt") (is : enclosingInit body pos = some (q, x)) :
      Touched body s pos (binderName x q)

/-- The expression that a match, or a value match that a binding holds,
dispatches on. -/
inductive Dispatched (s e : Tree) : Prop
  | stmt (kind : s.prod = "match_stmt") (is : s.kids.find? (·.prod == "expr") = some e)
  | value {v : Tree} (form : valueForm? s = some v) (is : v.kids.find? (·.prod == "expr") = some e)
      (other : ¬ (v.prod == "value_if") = true)

/-- What `P` admits of the parts of a statement. -/
structure StmtTells (Q : Type) (I : Store → Prop) (N : Place → Place) (V : Held → Held) (P : Act → Prop)
    (prm : RowParams) (src : Source) (act : ActId) (body : List Tree) (caller : String) (pos : SPos)
    (scope : List (String × String)) (fuel : Nat) (s : Tree) : Prop where
  /-- What is asked of the store stays so as a value is consumed. -/
  keep : ∀ u d t, I u → u.put (N d) none = some t → I t
  own : ∀ y, Touched body s pos y → ∀ b u, P ⟨b, Place.binding act y, u⟩
  exprs : ∀ e, RowExpr s e → ExprTells Q I N V P prm src act scope fuel e
  through : ∀ e q, Dispatched s e → scrutineeThrough? e = some q →
    if (measured? prm src q).isSome then ExprTells Q I N V P prm src act scope fuel (dispatchedExpr e)
    else PlaceTells Q I N V P prm src act scope fuel false q
  target : s.prod = "set_stmt" → ∀ q, s.kids.find? (·.prod == "place") = some q →
    PlaceTells Q I N V P prm src act scope fuel true q
  update : s.prod = "set_stmt" → ∀ u, updateOf prm src s = some u → PlaceTells Q I N V P prm src act scope fuel true u.place
  external : s.prod = "set_stmt" → ∀ u, targetUpdateOf? prm src caller s = some u →
    PlaceTells Q I N V P prm src act scope fuel true u.place
  parts : s.prod = "let_stmt" → (∃ z, formOf s = some z) → ∀ q, s.kids.find? (·.prod == "place") = some q →
    PlaceTells Q I N V P prm src act scope fuel (hasLeaf s.kids "move") q
  bounds : s.prod = "for_stmt" → ∀ b, s.kids.find? (·.prod == "for_binding") = some b →
    ∀ a ∈ b.kids.filter (·.prod == "atom"),
    AtomTells Q I N V P prm src act scope fuel a
  handles : s.prod = "atomic_stmt" → ∀ t ∈ atomicTargets s, PlaceTells Q I N V P prm src act scope fuel false t.2

/-! ## The functions that a statement's row is built of -/

section Rows

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {V : Held → Held} {P : Act → Prop}
  {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat} {s : Store}
  {mk : SourcePt → List Passed → Q} {R : Row Q → Store → Prop}

theorem finished {c : Control Q} : Follows I N V P (.finish c) s Ended := .done ⟨_, rfl⟩

/-- After a write nothing is asked of the store. -/
theorem write_then {p : Place} {v : Held} {k : Row Q} (told : ∀ b u, P ⟨b, p, u⟩)
    (next : ∀ t, Follows (fun _ => True) N V P k t R) : Follows I N V P (.write p v k) s R :=
  .free (.write (told _ _) (fun _ _ _ => trivial) fun t _ => next t)

theorem writes_then {ws : List (Place × Held)} {k : Row Q} (told : ∀ w ∈ ws, ∀ b u, P ⟨b, w.1, u⟩)
    (next : ∀ t, Follows (fun _ => True) N V P k t R) : Follows I N V P (writeAll ws k) s R := by
  induction ws generalizing I s with
  | nil => exact (next s).free
  | cons w ws ih =>
    exact write_then (told w List.mem_cons_self) fun _ => ih fun w mem => told w (List.mem_cons_of_mem _ mem)

theorem zip_told {A : Type} {xs : List A} {g : A → Place} {hs : List Held} (told : ∀ x ∈ xs, ∀ b u, P ⟨b, g x, u⟩) :
    ∀ w ∈ (xs.map g).zip hs, ∀ b u, P ⟨b, w.1, u⟩ := by
  intro w mem
  obtain ⟨x, from_, is⟩ := List.mem_map.mp (List.of_mem_zip (show (w.1, w.2) ∈ _ from mem)).1
  rw [← is]
  exact told x from_

theorem take_then {p : Place} {copy : Option Bool} {k : Held → Row Q} (told : ∀ b u, P ⟨b, p, u⟩)
    (keep : ∀ u d t, I u → u.put (N d) none = some t → I t) (next : ∀ h t, Follows I N V P (k h) t R) :
    Follows I N V P (takeOne p copy k) s R := by
  unfold takeOne
  split
  · exact .read (told _ _) fun _ _ => next _ _
  · exact .consume (told _ _) (fun _ => keep _ _ _) fun _ _ _ _ => next _ _
  · exact .stop

theorem held_then {ps : List (Place × Option Bool)} {k : List Held → Row Q} (told : ∀ w ∈ ps, ∀ b u, P ⟨b, w.1, u⟩)
    (keep : ∀ u d t, I u → u.put (N d) none = some t → I t) (next : ∀ hs t, Follows I N V P (k hs) t R) :
    Follows I N V P (takeHeld ps k) s R := by
  induction ps generalizing s k with
  | nil => exact next _ _
  | cons w ps ih =>
    exact take_then (told w List.mem_cons_self) keep fun _ _ =>
      ih (fun w mem => told w (List.mem_cons_of_mem _ mem)) fun _ _ => next _ _

theorem edge_done {info : PosLookup} {f : SourceFn} {from_ : SPos} {ph : Nat} {est : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {own : List String} :
    Follows I N V P (edge mk prm info f act from_ ph est target first own) s Ended := by
  unfold edge
  split
  · exact .stop
  · dsimp only
    split <;> exact finished

theorem passed_then {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row Q}
    (next : ∀ args, Follows I N V P (k args) s R) : Follows I N V P (withPassed ps hs k) s R := by
  unfold withPassed
  split
  · exact next _
  · exact .stop

theorem enter_done {t : CallTarget} {hs : List Held} {dest : Place} {resume : Option Q} :
    Follows I N V P (enterTarget mk t hs dest resume) s Ended := by
  unfold enterTarget
  refine passed_then fun _ => ?_
  repeat' first
    | exact .stop
    | exact finished
    | dsimp only
    | split

theorem apply_done {op : ObjectOp} {h : Held} {dest : Place} {next : Q} (reads : ∀ x, P x) :
    Follows I N V P (op.apply h dest next) s Ended := .every reads

theorem atoms_then {as : List Tree} {k : List Held → Row Q}
    (told : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a) (next : ∀ hs t, Follows I N V P (k hs) t Ended) :
    Follows I N V P (withAtoms prm src act scope fuel as k) s Ended := by
  induction as generalizing s k with
  | nil => exact next _ _
  | cons a as ih =>
    rw [withAtoms]
    exact told a List.mem_cons_self _ _ fun _ _ =>
      ih (fun b mem => told b (List.mem_cons_of_mem _ mem)) fun _ _ => next _ _

theorem exprs_then {es : List Tree} {k : List Held → Row Q}
    (told : ∀ e ∈ es, ExprTells Q I N V P prm src act scope fuel e) (next : ∀ hs t, Follows I N V P (k hs) t Ended) :
    Follows I N V P (withExprs prm src act scope fuel es k) s Ended := by
  induction es generalizing s k with
  | nil => exact next _ _
  | cons e es ih =>
    rw [withExprs]
    exact (told e List.mem_cons_self).value _ _ fun _ _ =>
      ih (fun b mem => told b (List.mem_cons_of_mem _ mem)) fun _ _ => next _ _

theorem args_then {as : List (String × Tree)} {k : List (String × Held) → Row Q}
    (told : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a.2) (next : ∀ hs t, Follows I N V P (k hs) t Ended) :
    Follows I N V P (withArgs prm src act scope fuel as k) s Ended := by
  refine atoms_then (fun a mem => ?_) fun _ _ => next _ _
  obtain ⟨b, from_, rfl⟩ := List.mem_map.mp mem
  exact told b from_

theorem call_done {g : SourceFn} {as : List (String × Tree)} {dests : List Place} {resume : Option Q}
    (told : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a.2) :
    Follows I N V P (callRow mk prm src act scope fuel g as dests resume) s Ended := by
  refine args_then told fun _ _ => ?_
  split
  · exact finished
  · exact .stop

theorem target_done {t : CallTarget} {as : List Tree} {dest : Place} {resume : Option Q}
    (told : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a) :
    Follows I N V P (targetRow mk prm src act scope fuel t as dest resume) s Ended :=
  atoms_then told fun _ _ => enter_done

theorem start_done {t : CallTarget} {as : List Tree} {dest : Option Place} {resume : Option Q}
    (told : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a) :
    Follows I N V P (startTargetRow mk prm src act scope fuel t as dest resume) s Ended := by
  refine atoms_then told fun _ _ => passed_then fun _ => ?_
  repeat' first
    | exact .stop
    | exact finished
    | split

theorem tail_done {info : PosLookup} {pt : SourcePt} {f : SourceFn} {as : List Tree}
    (told : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a) :
    Follows I N V P (tailRow mk prm src info pt act scope fuel f as) s Ended :=
  atoms_then told fun _ _ => passed_then fun _ => finished

theorem updated_then {q : Tree} {moves : Bool} {k : Place → Held → Row Q}
    (told : PlaceTells Q I N V P prm src act scope fuel true q)
    (keep : ∀ u d t, I u → u.put (N d) none = some t → I t) (next : ∀ p h t, Follows I N V P (k p h) t Ended) :
    Follows I N V P (takeUpdated prm src act scope fuel q moves k) s Ended := by
  refine told _ _ fun kp t at_ => ?_
  split
  · exact .consume (at_ _ _ fun _ => rfl) (fun _ => keep _ _ _) fun _ _ _ _ => next _ _ _
  · exact .read (at_ _ _ fun _ => rfl) fun _ _ => next _ _ _

/-! ## The operands of a call -/

section Calls

variable {e : Tree}

theorem named_operands {ck : List Tree} {ps : List String} {a : String × Tree}
    (mem : a ∈ ((callArgs ck).zip ps).map fun ((n, a), p) => (n.getD p, a)) : a.2 ∈ (callArgs ck).map (·.2) := by
  obtain ⟨⟨⟨n, b⟩, p⟩, from_, rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨_, (List.of_mem_zip from_).1, rfl⟩

theorem call_operands {g : SourceFn} {as : List (String × Tree)} (is : callOf prm src e = some (g, as)) :
    ∀ a ∈ as, a.2 ∈ operandsOf e := by
  unfold callOf at is
  split at is
  · rename_i kids
    unfold operandsOf
    rw [kids]
    repeat' split at is
    · cases is
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp is
      cases eq
      exact fun _ => named_operands
    · cases is
  · cases is

theorem spawn_operands {g : SourceFn} {as : List (String × Tree)} (is : spawnOf prm src e = some (g, as)) :
    ∀ a ∈ as, a.2 ∈ operandsOf e := by
  unfold spawnOf at is
  split at is
  · rename_i marked
    unfold spawnCall? at marked
    split at marked
    · rename_i kids
      unfold operandsOf
      rw [kids]
      split at marked
      · cases marked
        split at is
        · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp is
          cases eq
          exact fun _ => named_operands
        · cases is
      · cases marked
    · cases marked
  · cases is

theorem object_operands {op : ObjectOp} {as : List Tree} (is : objectOf prm src e = some (op, as)) :
    ∀ a ∈ as, a ∈ operandsOf e := by
  unfold objectOf at is
  split at is
  · rename_i kids
    unfold operandsOf
    rw [kids]
    repeat' split at is
    all_goals cases is
    exact fun _ mem => mem
  · cases is

theorem instance_operands {caller : String} {marked : Option String} {t : CallTarget} {as : List Tree}
    (is : instanceOf? prm src caller marked e = some (t, as)) : ∀ a ∈ as, a ∈ operandsOf e := by
  unfold instanceOf? at is
  split at is
  · rename_i kids
    unfold operandsOf
    rw [kids]
    repeat' split at is
    · cases is
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp is
      cases eq
      exact fun _ mem => mem
    · cases is
  · cases is

theorem tail_operands {f : SourceFn} {as : List Tree} (is : tailArgs prm src f e = some as) :
    ∀ a ∈ as, a ∈ operandsOf e := by
  unfold tailArgs at is
  split at is
  · rename_i kids
    unfold operandsOf
    rw [kids]
    repeat' split at is
    all_goals cases is
    exact fun _ mem => mem
  · cases is

end Calls

/-! ## The row of a statement -/

variable {info : PosLookup} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}

theorem StmtTells.update_args {u : UpdateCall} {body : List Tree} {caller : String} {pos : SPos} {stmt : Tree}
    (h : StmtTells Q I N V P prm src act body caller pos scope fuel stmt) (set : stmt.prod = "set_stmt")
    (is : updateOf prm src stmt = some u) :
    ∀ a ∈ u.rest, AtomTells Q I N V P prm src act scope fuel a.2 := by
  unfold updateOf at is
  split at is
  · rename_i called
    obtain ⟨e, found, called⟩ := Option.bind_eq_some_iff.mp called
    split at is
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp is
      cases eq
      exact fun a mem => (h.exprs e (.own set (by simp) found)).args _ (call_operands called a (List.mem_cons_of_mem _ mem))
    · cases is
  · cases is

theorem StmtTells.external_args {u : TargetUpdate} {body : List Tree} {caller : String} {pos : SPos} {stmt : Tree}
    (h : StmtTells Q I N V P prm src act body caller pos scope fuel stmt) (set : stmt.prod = "set_stmt")
    (is : targetUpdateOf? prm src caller stmt = some u) :
    ∀ a ∈ u.rest, AtomTells Q I N V P prm src act scope fuel a := by
  unfold targetUpdateOf? at is
  split at is
  · rename_i called
    obtain ⟨e, found, called⟩ := Option.bind_eq_some_iff.mp called
    split at is
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp is
      cases eq
      exact fun a mem => (h.exprs e (.own set (by simp) found)).args _ (instance_operands called a (List.mem_cons_of_mem _ mem))
    · cases is
  · cases is

section Selected

variable {body : List Tree} {caller : String} {pos : SPos} {stmt e : Tree}
  (h : StmtTells Q I N V P prm src act body caller pos scope fuel stmt)

include h

theorem StmtTells.call {g : SourceFn} {as : List (String × Tree)} (is : callOf prm src e = some (g, as))
    (at_ : RowExpr stmt e) : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a.2 :=
  fun a mem => (h.exprs e at_).args _ (call_operands is a mem)

theorem StmtTells.start {g : SourceFn} {as : List (String × Tree)} (is : spawnOf prm src e = some (g, as))
    (at_ : RowExpr stmt e) : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a.2 :=
  fun a mem => (h.exprs e at_).args _ (spawn_operands is a mem)

theorem StmtTells.instance_ {marked : Option String} {t : CallTarget} {as : List Tree}
    (is : instanceOf? prm src caller marked e = some (t, as)) (at_ : RowExpr stmt e) :
    ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a :=
  fun a mem => (h.exprs e at_).args _ (instance_operands is a mem)

theorem StmtTells.listed {t : CallTarget} {as : List Tree} (kind : stmt.prod = "let_stmt")
    (is : ((stmt.kids.find? (·.prod == "call")).bind fun c => instanceOf? prm src caller none (.node "expr" [c])) =
      some (t, as)) : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a := by
  obtain ⟨c, found, is⟩ := Option.bind_eq_some_iff.mp is
  exact h.instance_ is (.call kind found)

theorem StmtTells.object {r : ObjectOp × List Tree} (is : objectOf prm src e = some r) (at_ : RowExpr stmt e) :
    ∀ x, P x := (h.exprs e at_).object r is

/-- A match on what a reference leads to reads a measure of it, or the value
where it is. -/
theorem StmtTells.matched {q : Tree} {k : Held → Row Q} {through : KeyedPlace → Held → Row Q}
    (is : scrutineeThrough? e = some q) (at_ : Dispatched stmt e) (value : ∀ h t, Follows I N V P (k h) t Ended)
    (place : ∀ kp h t, Follows I N V P (through kp h) t Ended) :
    Follows I N V P (if (measured? prm src q).isSome then withExpr prm src act scope fuel (dispatchedExpr e) k
      else withPlace prm src act scope fuel q fun q => .read q.place (through q)) s Ended := by
  have told := h.through e q at_ is
  split at told
  · rename_i yes
    rw [ite_eq_left yes]
    exact told.value _ _ value
  · rename_i no
    rw [ite_eq_right no]
    exact told _ _ fun _ _ at_ => .read (at_ _ _ fun no => no) fun _ _ => place _ _ _

/-- A destructuring takes the value of its place. -/
theorem StmtTells.taken {q : Tree} {k : KeyedPlace → Held → Row Q} (kind : stmt.prod = "let_stmt")
    (form : ∃ z, formOf stmt = some z) (is : stmt.kids.find? (·.prod == "place") = some q)
    (next : ∀ kp h t, Follows I N V P (k kp h) t Ended) :
    Follows I N V P (withPlace prm src act scope fuel q fun q =>
      (if hasLeaf stmt.kids "move" then (fun p k => Row.consume p k) else Row.read) q.place (k q)) s Ended := by
  refine h.parts kind form q is _ _ fun kp t at_ => ?_
  by_cases moves : hasLeaf stmt.kids "move" = true
  · rw [ite_eq_left moves]
    exact .consume (at_ _ _ fun _ => moves) (fun _ => h.keep _ _ _) fun _ _ _ _ => next _ _ _
  · rw [ite_eq_right moves]
    exact .read (at_ _ _ fun no => nomatch no) fun _ _ => next _ _ _

end Selected

theorem bounds_then {as : List Tree} {lo hi : Tree} {k : Held → Held → Row Q}
    (told : ∀ a ∈ as, AtomTells Q I N V P prm src act scope fuel a) (is : as = [lo, hi])
    (next : ∀ l u t, Follows I N V P (k l u) t Ended) :
    Follows I N V P (withAtom prm src act scope fuel lo fun l => withAtom prm src act scope fuel hi fun u => k l u) s
      Ended := by
  subst is
  exact told lo List.mem_cons_self _ _ fun _ _ => told hi (by simp) _ _ fun _ _ => next _ _ _

theorem propagate_then {outcome : Owned → Except String (Bool × Owned)} {yes : Owned → Row Q} {no : Held → Row Q}
    (ok : ∀ x, Follows I N V P (yes x) s R) (bad : ∀ h, Follows I N V P (no h) s R) (h : Held) :
    Follows I N V P (propagateCont outcome yes no h) s R := by
  unfold propagateCont
  repeat' first
    | exact .stop
    | exact ok _
    | exact bad _
    | split

theorem handles_then {ps : List Tree} {k : List ObjId → Row Q}
    (told : ∀ q ∈ ps, PlaceTells Q I N V P prm src act scope fuel false q)
    (next : ∀ os t, Follows I N V P (k os) t Ended) :
    Follows I N V P (withHandles prm src act scope fuel ps k) s Ended := by
  induction ps generalizing s k with
  | nil => exact next _ _
  | cons q ps ih =>
    rw [withHandles]
    refine told q List.mem_cons_self _ _ fun _ _ at_ => .read (at_ _ _ fun h => h) fun _ _ => ?_
    split
    · exact ih (fun b mem => told b (List.mem_cons_of_mem _ mem)) fun _ _ => next _ _
    · exact .stop

end Rows

/-- Show which expression of the statement the row evaluates. -/
local macro "rowExpr" : tactic => `(tactic| first
  | exact RowExpr.own (by assumption) (by simp) (by assumption)
  | exact RowExpr.value (by assumption) (by assumption)
  | exact RowExpr.right (by assumption) (by assumption) (by assumption)
  | exact RowExpr.tried (by assumption) (by assumption) (by assumption)
  | exact RowExpr.call (by assumption) (by assumption)
  | exact RowExpr.alone (by assumption) (by assumption))

section Conditions

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {V : Held → Held} {P : Act → Prop} {s : Store}
  {R : Row Q → Store → Prop}

theorem either {c : Prop} [Decidable c] {a b : Row Q} (yes : Follows I N V P a s R) (no : Follows I N V P b s R) :
    Follows I N V P (if c then a else b) s R := by
  split
  · exact yes
  · exact no

theorem nothing_then {k : Row Q} (next : ∀ t, Follows (fun _ => True) N V P k t R) :
    Follows I N V P (writeAll [] k) s R := (next s).free

/-- The bindings that hold a return's values, each with what is taken of it. -/
theorem kept_told {n : Nat} {g : Nat → Place} {c : Nat → Option Bool} (told : ∀ i, ∀ b u, P ⟨b, g i, u⟩) :
    ∀ w ∈ (((List.range n).map g).zip (List.range n)).map (fun x => (x.1, c x.2)), ∀ b u, P ⟨b, w.1, u⟩ := by
  intro w mem
  obtain ⟨⟨p, i⟩, from_, eq⟩ := List.mem_map.mp mem
  obtain ⟨j, _, is⟩ := List.mem_map.mp (List.of_mem_zip from_).1
  subst eq
  subst is
  exact told j

theorem slots_told {n : Nat} {g : Nat → Place} {c : Nat → Option Bool} (told : ∀ i, ∀ b u, P ⟨b, g i, u⟩) :
    ∀ w ∈ (List.range n).map (fun i => (g i, c i)), ∀ b u, P ⟨b, w.1, u⟩ := by
  intro w mem
  obtain ⟨i, _, eq⟩ := List.mem_map.mp mem
  subst eq
  exact told i

end Conditions

/-- Keep the rows of the statement's own form. -/
local macro "ownForm" : tactic => `(tactic|
  (refine either edge_done ?_
   split
   all_goals try (exfalso; solve | contradiction | simp_all)))

/-- Show that a match dispatches on the expression. -/
local macro "dispatched" : tactic => `(tactic| first
  | exact Dispatched.stmt (by assumption) (by assumption)
  | exact Dispatched.value (by assumption) (by assumption) (by assumption))

/-- One step of a statement's row, whose parts `h` tells. -/
local macro "rowStep " h:ident : tactic => `(tactic| first
  | with_reducible exact .stop
  | with_reducible exact finished
  | with_reducible exact edge_done
  | with_reducible exact call_done (StmtTells.call $h (by assumption) (by rowExpr))
  | with_reducible exact target_done (StmtTells.instance_ $h (by assumption) (by rowExpr))
  | with_reducible exact target_done (StmtTells.listed $h (by assumption) (by assumption))
  | with_reducible exact start_done (StmtTells.instance_ $h (by assumption) (by rowExpr))
  | with_reducible refine args_then (StmtTells.start $h (by assumption) (by rowExpr)) fun _ _ => ?_
  | with_reducible exact .every (StmtTells.object $h (by assumption) (by rowExpr))
  | with_reducible refine StmtTells.matched $h (by assumption) (by dispatched) (fun _ _ => ?_) fun _ _ _ => ?_
  | with_reducible refine ExprTells.value (StmtTells.exprs $h _ (by rowExpr)) _ _ fun _ _ => ?_
  | with_reducible refine take_then (StmtTells.own $h _ (.kept (.hidden _))) (StmtTells.keep $h) fun _ _ => ?_
  | with_reducible refine held_then (kept_told fun _ => StmtTells.own $h _ (.kept (.hidden _))) (StmtTells.keep $h) fun _ _ => ?_
  | with_reducible refine nothing_then fun _ => ?_
  | with_reducible refine write_then (StmtTells.own $h _ (.kept (.hidden _))) fun _ => ?_
  | with_reducible refine write_then (StmtTells.own $h _ (.binder (by assumption))) fun _ => ?_
  | with_reducible refine writes_then (zip_told fun _ _ => StmtTells.own $h _ (.kept (.hidden _))) fun _ => ?_
  | with_reducible refine writes_then (zip_told fun _ mem => StmtTells.own $h _ (.after mem)) fun _ => ?_
  | dsimp only
  | split)

section Statements

variable {Q : Type} {I : Store → Prop} {N : Place → Place} {V : Held → Held} {P : Act → Prop}
  {prm : RowParams} {src : Source} {act : ActId} {s : Store} {mk : SourcePt → List Passed → Q}
  {info : PosLookup} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}

/-- The bindings of an arm are its own, whatever values they are given. -/
local macro "armStep " h:ident : tactic => `(tactic|
  (with_reducible refine writes_then (fun w mem => ?_) fun _ => ?_
   · first
     | (split at mem
        · rename_i at_ _
          split at mem
          · obtain ⟨⟨fld, b⟩, from_, got⟩ := List.mem_filterMap.mp mem
            obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.mp got
            obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp got
            subst same
            exact StmtTells.own $h _ (.kept (.arm at_ from_))
          · cases mem
        · cases mem)))

set_option maxHeartbeats 8000000 in
theorem StmtTells.test_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod ∈ ["if_stmt", "value_if", "match_stmt"]) :
    Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with kind | kind | kind <;> simp only [stmtRow, kind] <;> ownForm
  all_goals repeat' first
    | armStep h
    | rowStep h

set_option maxHeartbeats 8000000 in
theorem StmtTells.give_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod = "give_stmt") : Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [stmtRow, kind]
  ownForm
  all_goals repeat' first
    | with_reducible refine write_then (h.own _ (.given kind (by assumption))) fun _ => ?_
    | rowStep h

set_option maxHeartbeats 8000000 in
theorem StmtTells.set_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod = "set_stmt") : Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [stmtRow, kind]
  ownForm
  all_goals repeat' first
    | (refine h.target kind _ (by assumption) _ _ fun _ _ at_ => ?_
       repeat' first
         | with_reducible exact .stop
         | with_reducible exact edge_done
         | with_reducible refine write_then (fun _ _ => at_ _ _ fun _ => rfl) fun _ => ?_
         | with_reducible refine .read (at_ _ _ fun _ => rfl) fun _ _ => ?_
         | with_reducible refine write_then (h.own _ (.kept .displaced)) fun _ => ?_
         | dsimp only
         | split)
    | (unfold updateRow
       refine updated_then (h.update kind _ (by assumption)) h.keep fun _ _ _ =>
         args_then (h.update_args kind (by assumption)) fun _ _ => ?_)
    | (unfold targetUpdateRow
       exact updated_then (h.external kind _ (by assumption)) h.keep fun _ _ _ =>
         atoms_then (h.external_args kind (by assumption)) fun _ _ => enter_done)
    | rowStep h

set_option maxHeartbeats 8000000 in
theorem StmtTells.call_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod = "expr_stmt") : Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [stmtRow, kind]
  ownForm
  all_goals repeat' rowStep h

set_option maxHeartbeats 8000000 in
theorem StmtTells.return_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod = "return_stmt") : Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [stmtRow, routeReturn, kind]
  have es : ∀ e ∈ pi.stmt.kids.filter (·.prod == "expr"), ExprTells Q I N V P prm src act pi.scope pi.fuel e :=
    fun e mem => h.exprs e (.listed kind mem)
  generalize pi.stmt.kids.filter (·.prod == "expr") = xs at es ⊢
  ownForm
  all_goals repeat' first
    | (with_reducible refine tail_done fun a mem => ?_
       exact (es _ List.mem_cons_self).args _ (tail_operands (by assumption) a mem))
    | (with_reducible refine call_done fun a mem => ?_
       exact (es _ List.mem_cons_self).args _ (call_operands (by assumption) a mem))
    | (with_reducible refine target_done fun a mem => ?_
       exact (es _ List.mem_cons_self).args _ (instance_operands (by assumption) a mem))
    | exact .every ((es _ List.mem_cons_self).object _ (by assumption))
    | with_reducible refine (es _ List.mem_cons_self).value _ _ fun _ _ => ?_
    | with_reducible refine exprs_then es fun _ _ => ?_
    | refine held_then (slots_told fun i => h.own _ (.kept (.listed i))) h.keep fun _ _ => ?_
    | rowStep h

set_option maxHeartbeats 8000000 in
theorem StmtTells.loop_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod ∈ ["loop_stmt", "invariant_stmt", "break_stmt", "continue_stmt"]) :
    Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with kind | kind | kind | kind <;> simp only [stmtRow, kind] <;> ownForm
  all_goals repeat' rowStep h

set_option maxHeartbeats 12000000 in
theorem StmtTells.let_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod = "let_stmt") : Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [stmtRow, routeReturn, kind]
  ownForm
  all_goals repeat' first
    | with_reducible refine h.taken kind ⟨_, by assumption⟩ (by assumption) fun _ _ _ => ?_
    | with_reducible refine propagate_then (fun _ => ?_) (fun _ => ?_) _
    | (with_reducible refine writes_then (fun w mem => ?_) fun _ => ?_
       · first
         | (obtain ⟨⟨fld, b⟩, from_, got⟩ := List.mem_filterMap.mp mem
            obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.mp got
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp got
            split at from_
            · rename_i found
              obtain ⟨fb, inside, got⟩ := List.mem_filterMap.mp from_
              split at got
              · rename_i kids
                cases got
                exact h.own _ (.field kind ⟨_, by assumption⟩ found (List.mem_filter.mp inside).1 kids)
              · cases got
            · cases from_))
    | armStep h
    | rowStep h

set_option maxHeartbeats 8000000 in
theorem StmtTells.for_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod = "for_stmt") : Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [stmtRow, kind]
  ownForm
  all_goals repeat' first
    | with_reducible refine bounds_then (h.bounds kind _ (by assumption)) (by assumption) fun _ _ _ => ?_
    | with_reducible refine .read (h.own _ (.kept (.counter kind)) _ _) fun _ _ => ?_
    | with_reducible refine .read (h.own _ (.kept (.hidden _)) _ _) fun _ _ => ?_
    | with_reducible refine write_then (h.own _ (.kept (.counter kind))) fun _ => ?_
    | with_reducible refine write_then (h.own _ (.kept .displaced)) fun _ => ?_
    | rowStep h

set_option maxHeartbeats 8000000 in
theorem StmtTells.atomic_row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod = "atomic_stmt") : Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [stmtRow, kind]
  have handles : ∀ q ∈ (atomicTargets pi.stmt).map (·.2),
      PlaceTells Q I N V P prm src act pi.scope pi.fuel false q := by
    intro q mem
    obtain ⟨t, from_, rfl⟩ := List.mem_map.mp mem
    exact h.handles kind t from_
  ownForm
  all_goals repeat' first
    | with_reducible refine handles_then handles fun _ _ => ?_
    | (with_reducible refine writes_then (fun w mem => ?_) fun _ => ?_
       · obtain ⟨⟨t, o⟩, from_, rfl⟩ := List.mem_map.mp mem
         exact h.own _ (.kept (.atomic (List.of_mem_zip from_).1)))
    | rowStep h

/-- The forms of statement that have a row. -/
def rowKinds : List String :=
  ["let_stmt", "value_if", "set_stmt", "expr_stmt", "return_stmt", "give_stmt", "if_stmt", "match_stmt", "loop_stmt",
    "for_stmt", "break_stmt", "continue_stmt", "invariant_stmt", "atomic_stmt"]

/-- **Every access of a statement's row is admitted**, where `P` admits what its
parts evaluate. -/
theorem StmtTells.row (h : StmtTells Q I N V P prm src act f.body pt.fn pt.pos pi.scope pi.fuel pi.stmt)
    (kind : pi.stmt.prod ∈ rowKinds) : Follows I N V P (stmtRow mk prm src info pt act f pi) s Ended := by
  simp only [rowKinds, List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with kind | kind | kind | kind | kind | kind | kind | kind | kind | kind | kind | kind | kind | kind
  · exact h.let_row kind
  · exact h.test_row (by simp [kind])
  · exact h.set_row kind
  · exact h.call_row kind
  · exact h.return_row kind
  · exact h.give_row kind
  · exact h.test_row (by simp [kind])
  · exact h.test_row (by simp [kind])
  · exact h.loop_row (by simp [kind])
  · exact h.for_row kind
  · exact h.loop_row (by simp [kind])
  · exact h.loop_row (by simp [kind])
  · exact h.loop_row (by simp [kind])
  · exact h.atomic_row kind

end Statements

#print axioms StmtTells.row

end Kernel.RowRuns
