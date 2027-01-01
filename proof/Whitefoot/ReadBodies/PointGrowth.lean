module

public import Whitefoot.ReadBodies.Body
public import Whitefoot.ReadBodies.Growth

/-!
# What the later points of a body leave of an earlier one

Every reading of a point only adds to the offsets, symbols and captures made so
far. So what an event of one node recorded is still there in the finished body
(`readPoint_final`).
-/

@[expose] public section

namespace Kernel.ReadBodies

variable {Ty α β σ : Type}

attribute [local irreducible] Grows

/-! ## The forms of a reading -/

unseal Grows in
/-- A reading that keeps what was there and answers as `P` says. -/
theorem Grows.both {x : Rd Ty α} {f : α → Rd Ty β} {P : α → Prop}
    (first : ∀ m a m', x.run m = .ok (a, m') → Grown m m' ∧ P a) (next : ∀ a, P a → Grows (f a)) :
    Grows (x >>= f) := fun m b m'' h => by
  obtain ⟨a, m', one, two⟩ := bind_ok h
  exact (first m a m' one).1.trans (next a (first m a m' one).2 m' b m'' two)

unseal Grows in
/-- A change of the events in progress, the finished nodes and the
declarations. -/
theorem Grows.modify {f : Made Ty → Made Ty} (offsets : ∀ m, (f m).offsets = m.offsets)
    (syms : ∀ m, (f m).syms = m.syms) (captures : ∀ m, (f m).captures = m.captures) :
    Grows (modify f : Rd Ty PUnit) := fun m a m' h => by
  have h : (Except.ok (PUnit.unit, f m) : Except Unread (PUnit × Made Ty)) = .ok (a, m') := h
  cases h
  refine ⟨?_, fun j lt => ?_, fun e mem => ?_, fun e mem => .inl ?_, fun e mem => ?_⟩
  · rw [offsets]; exact Nat.le_refl _
  · simp only [offsets]
  · rw [syms]; exact mem
  · rw [syms] at mem; exact mem
  · rw [captures]; exact mem

unseal Grows in
theorem Grows.get : Grows (get : Rd Ty (Made Ty)) := fun m a m' h => by
  have h : (Except.ok (m, m) : Except Unread (Made Ty × Made Ty)) = .ok (a, m') := h
  cases h
  exact .refl _

theorem Grows.map {x : Rd Ty α} {f : α → β} (h : Grows x) : Grows (f <$> x) := by
  rw [map_eq_pure_bind]
  exact h.bind fun _ => .pure _

theorem Grows.mapM {f : α → Rd Ty β} (h : ∀ a, Grows (f a)) : ∀ l : List α, Grows (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact .pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (h a).bind fun _ => (Grows.mapM h l).bind fun _ => .pure _

theorem Grows.forM {f : α → Rd Ty PUnit} : ∀ {l : List α}, (∀ a ∈ l, Grows (f a)) → Grows (l.forM f)
  | [], _ => Grows.pure _
  | a :: _, h => (h a List.mem_cons_self).bind fun _ => Grows.forM fun b mem => h b (List.mem_cons_of_mem _ mem)

theorem Grows.forIn {f : α → σ → Rd Ty (ForInStep σ)} (h : ∀ a b, Grows (f a b)) :
    ∀ (l : List α) (b : σ), Grows (forIn l b f)
  | [], b => by rw [List.forIn_nil]; exact .pure _
  | a :: l, b => by
    rw [List.forIn_cons]
    refine (h a b).bind fun r => ?_
    cases r with
    | done => exact .pure _
    | yield => exact Grows.forIn h l _

unseal Grows in
/-- A loop keeps what each turn of it keeps of what it gathers. -/
theorem forIn_keeps {f : α → σ → Rd Ty (ForInStep σ)} {P : σ → Prop}
    (turn : ∀ a b, P b → ∀ m r m', (f a b).run m = .ok (r, m') → Grown m m' ∧ ∃ b', r = .yield b' ∧ P b') :
    ∀ (l : List α) (b : σ), P b → ∀ m c m', (forIn l b f : Rd Ty σ).run m = .ok (c, m') → Grown m m' ∧ P c
  | [], b, hb, m, c, m', h => by
    rw [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨.refl _, hb⟩
  | a :: l, b, hb, m, c, m', h => by
    rw [List.forIn_cons] at h
    obtain ⟨r, m₁, one, two⟩ := bind_ok h
    obtain ⟨grown, b', rfl, hb'⟩ := turn a b hb _ _ _ one
    obtain ⟨later, hc⟩ := forIn_keeps turn l b' hb' _ _ _ two
    exact ⟨grown.trans later, hc⟩

/-- One form of a reading, or a reading shown to grow before. -/
local syntax "grows_step" : tactic

local macro_rules | `(tactic| grows_step) => `(tactic| split)
local macro_rules | `(tactic| grows_step) => `(tactic| refine Grows.bind ?_ fun _ => ?_)
local macro_rules | `(tactic| grows_step) => `(tactic| refine Grows.map ?_)
local macro_rules | `(tactic| grows_step) => `(tactic| refine Grows.forIn (fun _ _ => ?_) _ _)
local macro_rules | `(tactic| grows_step) => `(tactic| refine Grows.forM fun _ _ => ?_)
local macro_rules | `(tactic| grows_step) => `(tactic| refine Grows.mapM (fun _ => ?_) _)
local macro_rules | `(tactic| grows_step) => `(tactic| exact Grows.get)
local macro_rules | `(tactic| grows_step) => `(tactic| exact Grows.need _ _)
local macro_rules | `(tactic| grows_step) => `(tactic| exact Grows.placeTy _ _ _)
local macro_rules | `(tactic| grows_step) => `(tactic| exact Grows.throw _)
local macro_rules | `(tactic| grows_step) => `(tactic| exact Grows.pure _)
local macro_rules | `(tactic| grows_step) => `(tactic| assumption)

local macro "grows" : tactic => `(tactic| repeat' first | with_reducible grows_step | dsimp only)

/-! ## Expressions -/

variable (at_ : At Ty)

theorem atomOf_grows (n : Nat) (a : Tree) : Grows (atomOf at_ n a) := (reading_grows at_ n).1 a
local macro_rules | `(tactic| grows_step) => `(tactic| exact atomOf_grows _ _ _)

theorem placeOf_grows (n : Nat) (p : Tree) : Grows (placeOf at_ n p) := (reading_grows at_ n).2.1 p
local macro_rules | `(tactic| grows_step) => `(tactic| exact placeOf_grows _ _ _)

theorem emit_grows (e : Ev Ty) : Grows (emit e) := .modify (fun _ => rfl) (fun _ => rfl) fun _ => rfl
local macro_rules | `(tactic| grows_step) => `(tactic| exact emit_grows _)

theorem declare_grows (x : String) (t : Ty) (mode : BindMode) : Grows (declare x t mode) :=
  .modify (fun m => by split <;> rfl) (fun m => by split <;> rfl) fun m => by split <;> rfl
local macro_rules | `(tactic| grows_step) => `(tactic| exact declare_grows _ _ _)

theorem finish_grows (next : List Next) (counted : Option String) (direct : Option (List (Ev Ty))) :
    Grows (finish next counted direct) := .modify (fun _ => rfl) (fun _ => rfl) fun _ => rfl
local macro_rules | `(tactic| grows_step) => `(tactic| exact finish_grows _ _ _)

theorem atomsOf_grows (as : List Tree) :
    Grows (atomsOf at_ as) := by
  unfold atomsOf
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact atomsOf_grows _ _)

theorem operand_grows (o : Operand Ty) :
    Grows (Operand.leaf o) := by
  cases o with
  | val => exact .pure _
  | ref => exact .throw _
local macro_rules | `(tactic| grows_step) => `(tactic| exact operand_grows _)

theorem leavesOf_grows (as : List Tree) :
    Grows (leavesOf at_ as) := by
  unfold leavesOf
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact leavesOf_grows _ _)

theorem exprTy_grows (e : Tree) :
    Grows (At.exprTy at_ e) := by
  unfold At.exprTy
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact exprTy_grows _ _)

theorem valueOf_grows (e : Tree) :
    Grows (valueOf at_ e) := by
  unfold valueOf
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact valueOf_grows _ _)

theorem spend_grows (o : Operand Ty) :
    Grows (spend o) := by
  unfold spend
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact spend_grows _)

theorem spendAll_grows (as : List Tree) :
    Grows (spendAll at_ as) := by
  unfold spendAll
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact spendAll_grows _ _)

/-! ## Edges and bindings -/

theorem go_grows (target : Option Arrival) (established own : List String) (owes : Bool) :
    Grows (go at_ target established own owes) := by
  unfold go
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact go_grows _ _ _ _ _)

theorem goAt_grows (q : SPos) (ph : Nat) (passed : List Passed) :
    Grows (goAt (Ty := Ty) q ph passed) := by
  exact finish_grows _ _ _
local macro_rules | `(tactic| grows_step) => `(tactic| exact goAt_grows _ _ _)

theorem resume_grows (target : Option Arrival) :
    Grows (resume at_ target) := by
  unfold resume
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact resume_grows _ _)

theorem choice_grows (established : List String) (k : Nat) :
    Grows (choice at_ established k) := by
  unfold choice
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact choice_grows _ _ _)

theorem declareSource_grows (at' : SPos) (x : String) :
    Grows (declareSource at_ at' x) := by
  unfold declareSource
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact declareSource_grows _ _ _)

theorem declared_grows (x : String) :
    Grows (declared (Ty := Ty) x) := by
  unfold declared
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact declared_grows _)

theorem form_grows (r : String) (p : RPlace Ty) :
    Grows (form r p) := by
  unfold form
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact form_grows _ _)

theorem callArguments_grows (as : List Tree) :
    Grows (callArguments at_ as) := by
  unfold callArguments
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact callArguments_grows _ _)

theorem calleeOf_grows (name : String) :
    Grows (calleeOf at_ name) := by
  unfold calleeOf
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact calleeOf_grows _ _)

theorem checkUse_grows (p : RPlace Ty) (t : Ty) (sp : Spell) :
    Grows (checkUse at_ p t sp) := by
  unfold checkUse
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact checkUse_grows _ _ _ _)

theorem ready_grows (t : Ty) (s : Src Ty) :
    Grows (ready at_ t s) := by
  unfold ready
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact ready_grows _ _ _)

theorem readyAll_grows (values : List (Src Ty × Ty)) :
    Grows (readyAll at_ values) := by
  unfold readyAll
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact readyAll_grows _ _)

theorem call_grows (name : String) (as : List Tree) (dests : List String) (tail : Bool) :
    Grows (call at_ name as dests tail) := by
  unfold call
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact call_grows _ _ _ _ _)

theorem makeObject_grows (op : ObjectOp) (as : List Tree) (x : String) :
    Grows (makeObject at_ op as x) := by
  unfold makeObject
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact makeObject_grows _ _ _ _)

theorem intoBinding_grows (e : Tree) (x : String) :
    Grows (intoBinding at_ e x) := by
  unfold intoBinding
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact intoBinding_grows _ _ _)

theorem evalThen_grows (e : Tree) {plain : Rd Ty Unit} (h : Grows plain) :
    Grows (evalThen at_ e plain) := by
  unfold evalThen
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| refine evalThen_grows _ _ ?_)

theorem resumed_grows :
    Grows (resumed at_) := by
  unfold resumed
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact resumed_grows _)

theorem bindValue_grows (x : String) (mode : BindMode) (v : Value Ty) :
    Grows (bindValue x mode v) := by
  unfold bindValue
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact bindValue_grows _ _ _)

/-! ## Tests -/

theorem testValue_grows (e : Tree) :
    Grows (testValue at_ e) := by
  unfold testValue
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact testValue_grows _ _)

theorem branches_grows (established : List String) :
    Grows (branches at_ established) := by
  unfold branches
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact branches_grows _ _)

theorem armVariant_grows (t : Ty) (arm : Tree) :
    Grows (armVariant at_ t arm) := by
  unfold armVariant
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact armVariant_grows _ _ _)

theorem patternOf_grows (fields : List String) (binds : List (String × String)) :
    Grows (patternOf (Ty := Ty) fields binds) := by
  unfold patternOf
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact patternOf_grows _ _)

unseal Grows in
/-- What a reading that grows leaves of what was there. -/
theorem Grows.keeps {x : Rd Ty α} (h : Grows x) {m m' : Made Ty} {a : α} (run : x.run m = .ok (a, m')) :
    Grown m m' := h m a m' run

theorem arms_grows (established : List String) (s : Scrutinee Ty) (t : Ty) (temporary : List String) :
    Grows (arms at_ established s t temporary) := by
  unfold arms
  refine Grows.get.bind fun made => ?_
  dsimp only
  refine Grows.both (P := fun r => ∀ p ∈ r.2, Grows p) (forIn_keeps ?_ _ _ fun _ mem => by cases mem) fun r hr => ?_
  · intro a b hb m r m' h
    split at h <;> split at h <;> first
      | (obtain ⟨c, m₁, one, h⟩ := bind_ok h
         obtain ⟨rfl, rfl⟩ := pure_ok h
         exact ⟨(choice_grows _ _ _).keeps one, _, rfl, hb⟩)
      | (obtain ⟨rfl, rfl⟩ := pure_ok h
         refine ⟨.refl _, _, rfl, fun p mem => ?_⟩
         rcases List.mem_append.1 mem with mem | mem
         · exact hb p mem
         · rw [List.mem_singleton.1 mem]
           grows)
  · exact (finish_grows _ _ _).bind fun _ => Grows.forM fun p mem => hr p mem
local macro_rules | `(tactic| grows_step) => `(tactic| exact arms_grows _ _ _ _ _)

theorem holdEnum_grows (t : Ty) (s : Src Ty) :
    Grows (holdEnum at_ t s) := by
  unfold holdEnum
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact holdEnum_grows _ _ _)

theorem scrutinee_grows (e : Tree) :
    Grows (scrutinee at_ e) := by
  unfold scrutinee
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact scrutinee_grows _ _)

/-! ## Returns -/

theorem results_grows :
    Grows (At.results at_) := by
  unfold At.results
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact results_grows _)

theorem keptBack_grows :
    Grows (At.keptBack at_) := by
  unfold At.keptBack
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact keptBack_grows _)

theorem leave_grows (direct : List (Ev Ty)) :
    Grows (leave at_ direct) := by
  unfold leave
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact leave_grows _ _)

theorem returnWith_grows (values : List (Src Ty)) (established : List String) :
    Grows (returnWith at_ values established) := by
  unfold returnWith routeReturn
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact returnWith_grows _ _ _)

theorem returned_grows (v : Value Ty) :
    Grows (returned at_ v) := by
  unfold returned
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact returned_grows _ _)

theorem tailCall_grows (as : List Tree) :
    Grows (tailCall at_ as) := by
  unfold tailCall
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact tailCall_grows _ _)

theorem outcomes_grows (x : String) (l : Leaf Ty) (t : Ty) (taken temporary : List String) :
    Grows (outcomes at_ x l t taken temporary) := by
  unfold outcomes
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact outcomes_grows _ _ _ _ _ _)

/-! ## Assignments, starts and atomic statements -/

theorem store_grows (v : Value Ty) (taken : List String) :
    Grows (store at_ v taken) := by
  unfold store
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact store_grows _ _ _)

theorem assigned_grows (e : Tree) :
    Grows (assigned at_ e) := by
  unfold assigned
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact assigned_grows _ _)

theorem update_grows (name : String) (place : Tree) (moves : Bool) (rest : List Tree) :
    Grows (update at_ name place moves rest) := by
  unfold update
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact update_grows _ _ _ _ _)

theorem start_grows (name : String) (as : List Tree) (dest : Option String) :
    Grows (start at_ name as dest) := by
  unfold start
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact start_grows _ _ _ _)

theorem guardReads_grows (g : Tree) :
    Grows (guardReads at_ g) := by
  unfold guardReads
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact guardReads_grows _ _)

theorem beginAtomic_grows :
    Grows (beginAtomic at_) := by
  unfold beginAtomic
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact beginAtomic_grows _)

theorem targetAt_grows (a : SPos) :
    Grows (targetAt at_ a) := by
  unfold targetAt
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact targetAt_grows _ _)

/-! ## Statements -/

theorem spendTest_grows (l : Leaf Ty) :
    Grows (letNodes.spendTest l) := by
  unfold letNodes.spendTest
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact spendTest_grows _)

theorem spendRead_grows (l : Leaf Ty) :
    Grows (letNodes.spendRead l) := by
  unfold letNodes.spendRead
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact spendRead_grows _)

theorem letNodes_grows :
    Grows (letNodes at_) := by
  unfold letNodes
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact letNodes_grows _)

theorem countedNodes_grows :
    Grows (countedNodes at_) := by
  unfold countedNodes
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact countedNodes_grows _)

set_option maxHeartbeats 2000000 in
theorem stmtNodes_grows :
    Grows (stmtNodes at_) := by
  unfold stmtNodes
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact stmtNodes_grows _)

variable [DecidableEq Ty]

theorem declareHeld_grows (m : PartMove) :
    Grows (declareHeld at_ m) := by
  unfold declareHeld
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact declareHeld_grows _ _)

theorem holdNode_grows (m : PartMove) (second : Nat) :
    Grows (holdNode at_ m second) := by
  unfold holdNode
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact holdNode_grows _ _ _)

omit [DecidableEq Ty] in
theorem listNode_grows (es : List Tree) (i : Nat) (e : Tree) :
    Grows (listNode at_ es i e) := by
  unfold listNode
  grows
local macro_rules | `(tactic| grows_step) => `(tactic| exact listNode_grows _ _ _ _)

theorem pointNodes_grows (inp : Inputs Ty) (f : SourceFn) (types : BodyTypes Ty) (pos : SPos) (phase : Nat) :
    Grows (pointNodes inp f types pos phase) := by
  unfold pointNodes
  grows
/-! ## The finished body -/

/-- A point reads on from what the points before it made. -/
theorem readPoint_grown {inp : Inputs Ty} {f : SourceFn} {types : BodyTypes Ty} {p : BodyPt} {m m' : Made Ty}
    (h : readPoint inp f types p m = .ok m') : Grown m m' := by
  unfold readPoint at h
  cases run : (pointNodes inp f types p.1 p.2).run { m with evs := [], done := [] } with
  | error => rw [run] at h; cases h
  | ok r =>
    rw [run] at h
    cases h
    have kept := (pointNodes_grows inp f types p.1 p.2).keeps run
    exact ⟨kept.size, kept.offsets, kept.syms, kept.new, kept.captures⟩

end Kernel.ReadBodies
