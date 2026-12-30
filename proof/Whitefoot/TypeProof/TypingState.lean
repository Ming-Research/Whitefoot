import Whitefoot.Chapter6Statements

/-!
# Part L3, piece 11, part 2 (#1267)

A field's TYPE-8 rejection survives the rest of typing. For binders,
TYPE-6 separates the keys introduced together, and statement indices
separate them from the keys already in the context.
-/

namespace Kernel

open Modules (indexed StmtW ArmW LocalName FieldView)

variable {α β : Type}

namespace TypingState

/-! ## What typing can append to the state -/

/-- The resolution and semantic stages of chapter6Judgments cover these reports. -/
def Stages (xs : List Staged) : Prop :=
  ∀ x ∈ xs, x.1 = .resolution ∨ x.1 = .semantic

/-- A path is supplied by the source. Typing only adds uses of fields,
constructions and destructurings. -/
private def Outputs (s : TState) : Prop :=
  Stages s.staged ∧ ∀ u ∈ s.uses, u.kind.path? = none

private theorem initialOutputs : Outputs {} := by simp [Outputs, Stages]

private structure Grows (m : TM α) : Prop where
  run : ∀ s : TState, s.staged <+: (m.run s).2.staged
  keeps : ∀ s, Outputs s → Outputs (m.run s).2
  result : ∀ s t, (m.run s).1 = (m.run t).1

private theorem growsPure (x : α) : Grows (pure x) :=
  ⟨fun s => List.prefix_refl s.staged, fun _ h => h, fun _ _ => rfl⟩

private theorem growsBind {m : TM α} {f : α → TM β}
    (hm : Grows m) (hf : ∀ a, Grows (f a)) : Grows (m >>= f) :=
  ⟨fun s => (hm.run s).trans ((hf (m.run s).1).run (m.run s).2),
   fun s h => (hf (m.run s).1).keeps _ (hm.keeps s h), by
     intro s t
     change ((f (m.run s).1).run (m.run s).2).1 = ((f (m.run t).1).run (m.run t).2).1
     rw [hm.result s t]
     exact (hf _).result _ _⟩

private theorem growsMap (f : α → β) {m : TM α} (h : Grows m) : Grows (f <$> m) := by
  rw [map_eq_pure_bind]
  exact growsBind h fun _ => growsPure _

private theorem growsLoop (xs : List α) (b : β) {f : α → β → TM (ForInStep β)}
    (h : ∀ x y, Grows (f x y)) : Grows (forIn xs b f) := by
  induction xs generalizing b with
  | nil => rw [List.forIn_nil]; exact growsPure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine growsBind (h x b) fun r => ?_
    cases r with
    | done => exact growsPure _
    | yield => exact ih _

private theorem growsEmit {st : Modules.Stage} {r} (ok : st = .resolution ∨ st = .semantic) :
    Grows (emit st r) := by
  refine ⟨fun s => List.prefix_append s.staged [(st, r)], ?_, fun _ _ => rfl⟩
  intro s h
  refine ⟨?_, h.2⟩
  intro x hx
  rcases List.mem_append.mp (show x ∈ s.staged ++ [(st, r)] from hx) with old | new
  · exact h.1 x old
  · rw [List.mem_singleton.mp new]
    exact ok

private theorem growsEmitAll {st : Modules.Stage} {rs : List Modules.Rejection}
    (ok : st = .resolution ∨ st = .semantic) : Grows (emitAll st rs) := by
  refine ⟨fun s => List.prefix_append s.staged (rs.map (st, ·)), ?_, fun _ _ => rfl⟩
  intro s h
  refine ⟨?_, h.2⟩
  intro x hx
  rcases List.mem_append.mp (show x ∈ s.staged ++ rs.map (st, ·) from hx) with old | new
  · exact h.1 x old
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp new
    exact ok

private theorem growsWrites {cx : TCtx} : Grows (judgeWrites cx) := by
  refine ⟨fun s => List.prefix_append s.staged ((writeFaults cx s.writes).map (.semantic, ·)), ?_,
    fun _ _ => rfl⟩
  intro s h
  refine ⟨?_, h.2⟩
  intro x hx
  rcases List.mem_append.mp
    (show x ∈ s.staged ++ (writeFaults cx s.writes).map (.semantic, ·) from hx) with old | new
  · exact h.1 x old
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp new
    exact .inr rfl

private theorem growsNote {sc : NameScope} {owner : DeclId} {k : Modules.DeclRef → Modules.UseKind}
    {site} (ok : (k (owner.toRef sc.p.stdRoot)).path? = none) : Grows (note sc owner k site) := by
  refine ⟨fun s => List.prefix_refl s.staged, ?_, fun _ _ => rfl⟩
  intro s h
  refine ⟨h.1, ?_⟩
  intro u hu
  change u ∈ s.uses ++ [{ kind := k (owner.toRef sc.p.stdRoot), site }] at hu
  rcases List.mem_append.mp hu with old | new
  · exact h.2 u old
  · rw [List.mem_singleton.mp new]
    exact ok

private theorem growsModify {f : TState → TState} (h : ∀ s, (f s).staged = s.staged)
    (u : ∀ s, (f s).uses = s.uses) : Grows (modify f) := by
  constructor
  · intro s
    change s.staged <+: (f s).staged
    rw [h]
    exact List.prefix_refl _
  · intro s hs
    change Outputs (f s)
    simpa only [Outputs, h, u] using hs
  · exact fun _ _ => rfl

/-- Split the control flow only after taking apart the monadic operations.
A pure result can contain arbitrary matches on the types being checked. -/
local syntax "grow_step" : tactic
local macro_rules
  | `(tactic| grow_step) => `(tactic| first
      | with_reducible exact growsPure _
      | with_reducible exact growsEmit (.inl rfl)
      | with_reducible exact growsEmit (.inr rfl)
      | with_reducible exact growsEmitAll (.inl rfl)
      | with_reducible exact growsEmitAll (.inr rfl)
      | (with_reducible refine growsNote ?_); rfl
      | with_reducible refine growsModify (fun _ => rfl) (fun _ => rfl)
      | with_reducible refine growsLoop _ _ (fun _ _ => ?_)
      | with_reducible refine growsBind ?_ (fun _ => ?_)
      | with_reducible refine growsMap _ ?_
      | dsimp only
      | split)

private theorem growsElab {cx : TCtx} {pt site t} : Grows (cx.elab pt site t) := by
  unfold TCtx.elab
  repeat' grow_step

private theorem growsForm {cx : TCtx} {pt site t} : Grows (cx.form pt site t) := by
  unfold TCtx.form
  repeat' grow_step

set_option maxHeartbeats 1600000 in
private theorem growsWalk {cx pt p w offs} : Grows (walkTy cx pt p w offs) := by
  unfold walkTy
  repeat' grow_step

private theorem growsRead {cx pt p offs} : Grows (placeReadTy cx pt p offs) := by
  unfold placeReadTy
  repeat' first
    | with_reducible exact growsWalk
    | grow_step

private theorem growsBorrow {cx pt p offs} : Grows (borrowTy cx pt p offs) := by
  unfold borrowTy
  repeat' first
    | with_reducible exact growsWalk
    | grow_step

mutual
private theorem growsOffset {cx pt} : (a : Modules.AtomW) → Grows (offsetTy cx pt a)
  | .lit .. => by rw [offsetTy]; exact growsPure _
  | .read p => by rw [offsetTy]; exact growsBind (growsOffsets p) fun _ => growsRead
  | .move p => by rw [offsetTy]; exact growsBind (growsOffsets p) fun _ => growsRead
  | .borrow p => by rw [offsetTy]; exact growsBind (growsOffsets p) fun _ => growsBorrow

private theorem growsOffsets {cx pt} : (p : Modules.PlaceW) → Grows (placeOffsets cx pt p)
  | ⟨_, steps, _⟩ => by rw [placeOffsets]; exact growsSteps steps

private theorem growsSteps {cx pt} : (steps : List Modules.PStep) → Grows (stepsOffsets cx pt steps)
  | [] => by rw [stepsOffsets]; exact growsPure _
  | st :: rest => by
    rw [stepsOffsets]
    exact growsBind (growsStep st) fun _ => growsBind (growsSteps rest) fun _ => growsPure _

private theorem growsStep {cx pt} : (st : Modules.PStep) → Grows (stepOffsets cx pt st)
  | .index i => by rw [stepOffsets]; exact growsBind (growsOffset i) fun _ => growsPure _
  | .range lo hi => by
    rw [stepOffsets]
    exact growsBind (growsOffset lo) fun _ => growsBind (growsOffset hi) fun _ => growsPure _
  | .field _ => by rw [stepOffsets]; exact growsPure _
  | .payload _ _ => by rw [stepOffsets]; exact growsPure _
  | .referent => by rw [stepOffsets]; exact growsPure _
end

private theorem growsPlace {cx pt p w} : Grows (placeTy cx pt p w) := by
  unfold placeTy
  exact growsBind (growsOffsets p) fun _ => growsWalk

set_option maxHeartbeats 800000 in
private theorem growsAtom {cx pt a} : Grows (atomTy cx pt a) := by
  cases a <;> rw [atomTy]
  all_goals repeat' first
    | with_reducible exact growsOffset _
    | with_reducible exact growsElab
    | grow_step

/-- The right operand of an infix is checked after the left, and its result
is the one an empty diagnostic state gives. -/
theorem atomResult (cx : TCtx) (pt : Point) (a : Modules.AtomW) (s : TState) :
    ((atomTy cx pt a).run s).1 = ((atomTy cx pt a).run {}).1 :=
  (growsAtom (cx := cx) (pt := pt) (a := a)).result s {}

private theorem growsExpect {site m n} : Grows (expect site m n) := by
  unfold expect
  repeat' grow_step

set_option maxHeartbeats 800000 in
private theorem growsResolve {cx pt c} : Grows (resolveCallee cx pt c) := by
  unfold resolveCallee
  repeat' grow_step

private theorem growsArgs {cx pt ps row args} : Grows (checkArgs cx pt ps row args) := by
  unfold checkArgs
  repeat' first
    | with_reducible exact growsAtom
    | with_reducible exact growsExpect
    | with_reducible exact growsPlace
    | grow_step

private theorem growsOperands {cx pt args} : Grows (checkOperands cx pt args) := by
  unfold checkOperands
  repeat' first | with_reducible exact growsAtom | grow_step

set_option maxHeartbeats 1200000 in
private theorem growsInferred {cx pt c n} : Grows (Prelude.inferredArgs cx pt c n) := by
  unfold Prelude.inferredArgs
  repeat' first
    | with_reducible exact growsOperands
    | with_reducible exact growsAtom
    | grow_step

private theorem growsCallArgs {cx pt c n ps} : Grows (Prelude.callArgs cx pt c n ps) := by
  unfold Prelude.callArgs Prelude.writtenArgs
  repeat' first
    | with_reducible exact growsInferred
    | with_reducible exact growsOperands
    | grow_step

private theorem growsConstructed {cx pt c id v} : Grows (constructedTy cx pt c id v) := by
  unfold constructedTy
  repeat' first
    | with_reducible exact growsOperands
    | with_reducible exact growsArgs
    | grow_step

private theorem growsConstruction {cx pt c id v} : Grows (constructionTy cx pt c id v) := by
  unfold constructionTy
  repeat' first
    | with_reducible exact growsConstructed
    | with_reducible exact growsOperands
    | grow_step

private theorem growsMember {cx pt c r iface name} : Grows (memberCall cx pt c r iface name) := by
  unfold memberCall
  repeat' grow_step

private theorem growsDiscard {m : TM α} (h : Grows m) : Grows (discard m) :=
  growsMap (fun _ => PUnit.unit) h

set_option maxHeartbeats 1000000 in
private theorem growsCall {cx pt c} : Grows (callTy cx pt c) := by
  unfold callTy
  repeat' first
    | with_reducible exact growsResolve
    | with_reducible exact growsConstruction
    | with_reducible exact growsAtom
    | with_reducible exact growsDiscard growsAtom
    | with_reducible exact growsMember
    | with_reducible exact growsCallArgs
    | with_reducible exact growsOperands
    | with_reducible exact growsArgs
    | grow_step

private theorem growsExpr {cx pt e} : Grows (exprTy cx pt e) := by
  cases e <;> rw [exprTy]
  all_goals repeat' first
    | with_reducible exact growsAtom
    | with_reducible exact growsCall
    | grow_step

private theorem growsList {cx pt xs c} : Grows (binderListTy cx pt xs c) := by
  unfold binderListTy
  repeat' first | with_reducible exact growsCall | grow_step

private theorem growsAssign {cx pt t e live} : Grows (assignTy cx pt t e live) := by
  unfold assignTy
  repeat' first
    | with_reducible exact growsExpr
    | with_reducible exact growsPlace
    | with_reducible exact growsExpect
    | grow_step

private theorem growsJump {cx i label site} : Grows (jumpTy cx i label site) := by
  unfold jumpTy
  repeat' grow_step

private theorem growsArmName {cx i site s} : Grows (armNameTy cx i site s) := by
  unfold armNameTy
  repeat' grow_step

set_option maxHeartbeats 600000 in
private theorem growsMatch {cx i scope e arms} : Grows (matchTy cx i scope e arms) := by
  unfold matchTy
  repeat' first
    | with_reducible exact growsExpr
    | with_reducible exact growsArmName
    | grow_step

private theorem growsOperand {id site actual} : Grows (destructureOperand id site actual) := by
  unfold destructureOperand
  repeat' grow_step

private theorem growsDestr {cx i scope site q binds rest src} :
    Grows (destrTy cx i scope site q binds rest src) := by
  unfold destrTy
  repeat' first
    | with_reducible exact growsPlace
    | with_reducible exact growsOperand
    | grow_step

private theorem growsOffsetLiterals {cx pt s} : Grows (checkOffsetLiterals cx pt s) := by
  unfold checkOffsetLiterals
  repeat' first
    | with_reducible exact growsDiscard growsAtom
    | with_reducible exact growsAtom
    | grow_step

private theorem growsReferences {cx pt s} : Grows (checkReferences cx pt s) := by
  unfold checkReferences
  repeat' first
    | with_reducible exact growsOffsetLiterals
    | grow_step

private theorem growsAtomic {cx i scope hs} : Grows (atomicTy cx i scope hs) := by
  induction hs with
  | nil => rw [atomicTy]; exact growsPure _
  | cons h hs ih =>
    rw [atomicTy]
    refine growsBind growsExpr fun _ => growsBind ih fun _ => ?_
    split <;> exact growsPure _

local syntax "grow_body" : tactic
local macro_rules
  | `(tactic| grow_body) => `(tactic| repeat' first
    | with_reducible exact growsExpr
    | with_reducible exact growsDiscard growsExpr
    | with_reducible exact growsList
    | with_reducible exact growsDestr
    | with_reducible exact growsAssign
    | with_reducible exact growsCall
    | with_reducible exact growsAtom
    | with_reducible exact growsExpect
    | with_reducible exact growsJump
    | with_reducible exact growsAtomic
    | with_reducible exact growsMatch
    | with_reducible exact growsReferences
    | grow_step)

set_option maxHeartbeats 1000000 in
private theorem growsBody {cx} : Grows (bodyTy cx) := by
  unfold bodyTy
  grow_body

private theorem growsHeader {cx} : Grows (headerFaults cx) := by
  unfold headerFaults
  repeat' first | with_reducible exact growsForm | grow_step

theorem declarationOutputs (sc : NameScope) (inv : Inventory) :
    Stages (typeDeclState sc inv).1.staged ∧
    ∀ u ∈ (typeDeclState sc inv).1.uses, u.kind.path? = none :=
  (growsWrites (cx := (typeDeclState sc inv).2)).keeps _
    ((growsBody (cx := TCtx.of sc inv)).keeps _ ((growsHeader (cx := TCtx.of sc inv)).keeps _ initialOutputs))

theorem resolveStages (cx : TCtx) (pt : Point) (c : Modules.CallW) :
    Stages (Id.run ((resolveCallee cx pt c).run {})).2.staged :=
  ((growsResolve (cx := cx) (pt := pt) (c := c)).keeps _ initialOutputs).1

private theorem staged_header_prefix (sc : NameScope) (inv : Inventory) :
    ((headerFaults (TCtx.of sc inv)).run {}).2.staged <+: (typeDecl sc inv).1 :=
  ((growsBody (cx := TCtx.of sc inv)).run ((headerFaults (TCtx.of sc inv)).run {}).2).trans
    ((growsWrites (cx := (typeDeclState sc inv).2)).run _)

/-! ## What a computation returns, and what an empty rejection list implies -/

/-- A property of typing's return value for every initial state.
Used for both binder identity and the domain of binder types. -/
structure Returns (m : TM α) (P : α → Prop) : Prop where
  run : ∀ s, P (m.run s).1

theorem returnsPure {x : α} {P : α → Prop} (h : P x) :
    Returns (pure x) P := ⟨fun _ => h⟩

theorem returnsBind {m : TM α} {f : α → TM β} {P : α → Prop} {Q : β → Prop}
    (h : Returns m P) (k : ∀ a, P a → Returns (f a) Q) : Returns (m >>= f) Q :=
  ⟨fun s => (k _ (h.run s)).run (m.run s).2⟩

theorem returnsAfter {m : TM α} {f : α → TM β} {Q : β → Prop}
    (k : ∀ a, Returns (f a) Q) : Returns (m >>= f) Q :=
  ⟨fun s => (k (m.run s).1).run (m.run s).2⟩

private structure Clean (m : TM α) (P : Prop) : Prop where
  run : ∀ s, (m.run s).2.staged = [] → P

private theorem cleanLeft {m : TM α} {f : α → TM β} {P : Prop}
    (h : Clean m P) (k : ∀ a, Grows (f a)) : Clean (m >>= f) P := by
  constructor
  intro s empty
  obtain ⟨tail, eq⟩ := (k (m.run s).1).run (m.run s).2
  exact h.run s (List.append_eq_nil_iff.mp (eq.trans empty)).1

private theorem cleanRight {m : TM α} {f : α → TM β} {P : Prop}
    (k : ∀ a, Clean (f a) P) : Clean (m >>= f) P :=
  ⟨fun s => (k (m.run s).1).run (m.run s).2⟩

/-- A loop that always continues checks every element. In particular an
empty final list rules out a rejection even at the last field. -/
private theorem cleanLoop {xs : List α} {b : β} {f : α → β → TM (ForInStep β)}
    {P : α → Prop} (g : ∀ x y, Grows (f x y))
    (go : ∀ x y, Returns (f x y) (fun r => ∃ z, r = .yield z))
    (check : ∀ x y, Clean (f x y) (P x)) :
    Clean (forIn xs b f) (∀ x ∈ xs, P x) := by
  induction xs generalizing b with
  | nil => exact ⟨fun _ _ _ h => nomatch h⟩
  | cons a xs ih =>
    rw [List.forIn_cons]
    constructor
    intro s empty x hx
    rcases List.mem_cons.mp hx with eq | hx
    · subst x
      exact (cleanLeft (check a b) (f := fun
        | .done y => pure y
        | .yield y => forIn xs y f) (by
          intro r
          cases r
          · exact growsPure _
          · exact growsLoop _ _ g)).run s empty
    · obtain ⟨y, hy⟩ := (go a b).run s
      let next : ForInStep β → TM β := fun
        | .done z => pure z
        | .yield z => forIn xs z f
      have rest : ((next ((f a b).run s).1).run ((f a b).run s).2).2.staged = [] := empty
      rw [hy] at rest
      exact (ih (b := y)).run _ rest x hx

/-- A loop over a list with its positions checks every element of the list. -/
private theorem cleanIndexed {xs : List α} {m : TM β} {P : α → Prop}
    (h : Clean m (∀ y ∈ indexed xs, P y.2)) : Clean m (∀ x ∈ xs, P x) :=
  ⟨fun s empty x hx => by
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp hx
    have bound : i < (indexed xs).length := by simpa [indexed] using lt
    have mem : (i, xs[i]) ∈ indexed xs := by
      simpa [indexed, List.getElem_zip] using List.getElem_mem bound
    exact h.run s empty _ mem⟩

private theorem cleanEmitLoop {xs : List α} {b : β} {f : α → β → TM (ForInStep β)}
    (g : ∀ x y, Grows (f x y)) (reject : ∀ x y, Clean (f x y) False) :
    Clean (forIn xs b f) (xs = []) := by
  cases xs with
  | nil => exact ⟨fun _ _ => rfl⟩
  | cons x xs =>
    rw [List.forIn_cons]
    apply cleanLeft
    · exact ⟨fun s h => ((reject x b).run s h).elim⟩
    · intro r
      cases r
      · exact growsPure _
      · exact growsLoop _ _ g

private theorem cleanEmit {st r} : Clean (emit st r) False := by
  constructor
  intro s h
  change s.staged ++ [(st, r)] = [] at h
  simp at h

private theorem cleanExpect {e : Modules.ExprW} {m n : MT} :
    Clean (expect e m n) ((m.subst [] [] []).agrees (n.subst [] [] []) = true) := by
  unfold expect
  dsimp only
  split
  · rename_i same
    exact ⟨fun _ _ => same⟩
  · exact ⟨fun s empty => (cleanEmit.run s empty).elim⟩

private theorem cleanAfter {m : TM α} {f : α → TM β} {P : α → Prop} (h : ∀ a, Clean (f a) (P a)) (s : TState)
    (empty : ((m >>= f).run s).2.staged = []) : P (m.run s).1 :=
  (h (m.run s).1).run (m.run s).2 empty

set_option maxHeartbeats 1200000 in
/-- Where a call's arguments are judged with no report, each argument that has
a mode and type has its parameter's [TYPE-5]. -/
theorem checkArgs_agrees {cx : TCtx} {pt : Point} {formals : List (String × MT)} {row : List Modules.STok}
    {args : List (String × Modules.AtomW)} {s : TState}
    (empty : ((checkArgs cx pt formals row args).run s).2.staged = []) :
    ∀ x ∈ formals.zip args, ∀ actual, ((atomTy cx pt x.2.2).run {}).1 = some actual →
      (x.1.2.subst [] [] []).agrees (actual.subst [] [] []) = true := by
  suffices h : Clean (checkArgs cx pt formals row args) (∀ x ∈ formals.zip args, ∀ actual,
      ((atomTy cx pt x.2.2).run {}).1 = some actual →
        (x.1.2.subst [] [] []).agrees (actual.subst [] [] []) = true) from h.run s empty
  unfold checkArgs
  first
  | refine cleanLoop ?_ ?_ ?_
  | refine cleanLeft (cleanLoop ?_ ?_ ?_) (fun _ => growsPure _)
  · intro x y
    repeat' first
      | with_reducible exact growsAtom
      | with_reducible exact growsExpect
      | with_reducible exact growsPlace
      | grow_step
  · intro x y
    repeat' first
      | with_reducible refine returnsAfter (fun _ => ?_)
      | with_reducible exact returnsPure ⟨_, rfl⟩
      | dsimp only
      | split
  · intro x y
    constructor
    intro s empty actual read
    have here : ((atomTy cx pt x.2.2).run s).1 = some actual := (growsAtom.result s {}).trans read
    refine cleanAfter (P := fun r => r = some actual →
      (x.1.2.subst [] [] []).agrees (actual.subst [] [] []) = true) ?_ s empty here
    rintro (_ | found)
    · exact ⟨fun _ _ no => nomatch no⟩
    · constructor
      intro s empty same
      cases same
      refine (cleanLeft cleanExpect fun _ => ?_).run s empty
      repeat' first
        | with_reducible exact growsPlace
        | grow_step

/-- A reference parameter exempts its outer form alone. -/
theorem arguments_of_type8 {inv : Inventory} {pos : Option String} {site : Modules.Site} {t : Ty}
    (eq : type8Faults inv pos site t = []) : argumentForms inv t = [] := by
  unfold type8Faults at eq
  exact List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp eq).2

/-- A TYPE-8 check at a position with a placement requirement
covers both the outer type and all of its type arguments. -/
theorem placed_of_type8 {inv : Inventory} {pos : String} {site : Modules.Site} {t : Ty}
    (eq : type8Faults inv (some pos) site t = []) : noPlaceForms inv t = [] := by
  cases t with
  | named d ts cs fs =>
    by_cases h : (rowOf inv (.named d ts cs fs)).placement == .noPlace
    · simp [type8Faults, type8Fault, h] at eq
    · simpa [type8Faults, type8Fault, argumentForms, noPlaceForms, h] using eq
  | run paged elem =>
    cases paged <;> simp [type8Faults, type8Fault, rowOf, Rows.runSlice, Rows.runPaged] at eq
  | _ => rfl

/-- A header type with no report has none wherever its forms are located. -/
theorem type8_of_header {sc : NameScope} {inv : Inventory} {pos : Option String} {root : Nat}
    {parent : Modules.Site} {w : Modules.TyW} {t : Ty}
    (eq : headerType8Faults sc inv pos root parent w t = []) : type8Faults inv pos parent t = [] := by
  unfold headerType8Faults at eq
  dsimp only at eq
  obtain ⟨outer, forms⟩ := List.append_eq_nil_iff.mp eq
  have none_written : argumentForms inv t = [] := by
    cases h : argumentForms inv t with
    | nil => rfl
    | cons u us =>
      rw [h] at forms
      simp [placeForms] at forms
  have none_outer : (pos.bind fun p => type8Fault inv p parent t).toList = [] := by
    cases pos with
    | none => rfl
    | some pos =>
      simp only [Option.bind_some, type8Fault] at outer ⊢
      split at outer
      · simp at outer
      · rename_i h
        simp [h]
  unfold type8Faults
  rw [none_written]
  exact List.append_eq_nil_iff.mpr ⟨none_outer, rfl⟩

private theorem cleanFieldRejections (cx : TCtx) (fl : FieldView) (root : Nat) (t : Ty)
    {b : β} {f : Modules.Rejection → β → TM (ForInStep β)}
    (g : ∀ x y, Grows (f x y)) (reject : ∀ x y, Clean (f x y) False) :
    Clean (forIn (headerType8Faults cx.sc cx.inv (some (if fl.payload then "payload field" else "field"))
        root fl.site fl.ty t) b f) (noPlaceForms cx.inv t = []) := by
  constructor
  intro s empty
  have eq := (cleanEmitLoop g reject).run s empty
  exact placed_of_type8 (type8_of_header eq)

private def FieldOK (cx : TCtx) (fl : FieldView) : Prop :=
  ∀ ty, formTy cx.sc none fl.site fl.ty = .ok ty → noPlaceForms cx.inv ty = []

private theorem cleanField {cx : TCtx} {fl : FieldView} {m : TM α}
    (h : ∀ t, formTy cx.sc none fl.site fl.ty = .ok t → Clean m (noPlaceForms cx.inv t = [])) :
    Clean m (FieldOK cx fl) :=
  ⟨fun s empty t ok => (h t ok).run s empty⟩

set_option maxHeartbeats 800000 in
private theorem cleanHeader (cx : TCtx) :
    Clean (headerFaults cx) (∀ fl ∈ cx.sc.d.fields, FieldOK cx fl) := by
  unfold headerFaults
  refine cleanRight fun _ => cleanRight fun _ => cleanLeft ?_ (fun _ => ?_)
  · refine cleanIndexed (cleanLoop (P := fun y : Nat × FieldView => FieldOK cx y.2) ?_ ?_ ?_)
    · intro fl b
      repeat' first | with_reducible exact growsForm | grow_step
    · intro fl b
      repeat' first
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible exact returnsPure ⟨_, rfl⟩
        | dsimp only
        | split
    · intro fl b
      refine cleanField fun ty ok => ?_
      simp only [TCtx.form, ok, pure_bind]
      first
      | refine cleanLeft (cleanFieldRejections cx fl.2 _ ty ?_ ?_) (fun _ => growsPure _)
      | refine cleanFieldRejections cx fl.2 _ ty ?_ ?_
      · intro r y
        repeat' grow_step
      · intro r y
        exact cleanLeft cleanEmit (fun _ => growsPure _)
  · repeat' first | with_reducible exact growsForm | grow_step

/-- The only exemption at a parameter or result is the referent of
a reference parameter. The statement here only needs the owned case. -/
private def OwnedOK (cx : TCtx) (p : Modules.Param) : Prop :=
  (p.kind == "&") = false → ∀ b u, formTy cx.sc none cx.sc.d.site p.ty ≠ .ok (.run b u)

private theorem cleanOwned {cx : TCtx} {p : Modules.Param} {m : TM α}
    (h : (p.kind == "&") = false → ∀ b u, formTy cx.sc none cx.sc.d.site p.ty = .ok (.run b u) →
      Clean m False) : Clean m (OwnedOK cx p) :=
  ⟨fun s empty owned b u ok => (h owned b u ok).run s empty⟩

private theorem cleanRun {sc : NameScope} {inv : Inventory} {root : Nat} {site : Modules.Site}
    {w : Modules.TyW} {pos b u}
    {y : β} {f : Modules.Rejection → β → TM (ForInStep β)}
    (g : ∀ x y, Grows (f x y)) (reject : ∀ x y, Clean (f x y) False) :
    Clean (forIn (headerType8Faults sc inv (some pos) root site w (.run b u)) y f) False := by
  constructor
  intro s empty
  have eq := type8_of_header ((cleanEmitLoop g reject).run s empty)
  cases b <;> simp [type8Faults, type8Fault, rowOf, Rows.runSlice, Rows.runPaged] at eq

set_option maxHeartbeats 1200000 in
private theorem cleanOwnedHeader (cx : TCtx) :
    Clean (headerFaults cx) (∀ p ∈ cx.sc.d.header.params ++ cx.sc.d.header.results, OwnedOK cx p) := by
  suffices h : Clean (headerFaults cx) (∀ x ∈ cx.sc.d.header.params, OwnedOK cx x) ∧
      Clean (headerFaults cx) (∀ x ∈ cx.sc.d.header.results, OwnedOK cx x) by
    exact ⟨fun s empty p hp => (List.mem_append.mp hp).elim
      (h.1.run s empty p) (h.2.run s empty p)⟩
  constructor
  all_goals
    unfold headerFaults
    first
    | refine cleanLeft (cleanIndexed (cleanLoop (P := fun y : Nat × Modules.Param => OwnedOK cx y.2) ?_ ?_ ?_)) (fun _ => ?_)
    | refine cleanRight fun _ => cleanLeft (cleanIndexed (cleanLoop (P := fun y : Nat × Modules.Param => OwnedOK cx y.2) ?_ ?_ ?_)) (fun _ => ?_)
    · intro x y
      repeat' first | with_reducible exact growsForm | grow_step
    · intro x y
      repeat' first
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible exact returnsPure ⟨_, rfl⟩
        | dsimp only
        | split
    · intro x y
      refine cleanOwned fun owned b u ok => ?_
      simp only [TCtx.form, ok, pure_bind, type8ParameterPosition, owned, Bool.false_eq_true,
        ↓reduceIte]
      first
      | refine cleanLeft (cleanRun ?_ ?_) (fun _ => growsPure _)
      | refine cleanRun ?_ ?_
      · intro r z
        repeat' grow_step
      · intro r z
        exact cleanLeft cleanEmit (fun _ => growsPure _)
    · repeat' first | with_reducible exact growsForm | grow_step

theorem headerNoRun {sc : NameScope} {inv : Inventory} (clean : (typeDecl sc inv).1 = [])
    {x : Modules.Param} (mem : x ∈ sc.d.header.params ++ sc.d.header.results)
    (owned : (x.kind == "&") = false) (b : Bool) (u : Ty) :
    elabTy sc none sc.d.site x.ty ≠ .ok (.run b u) := by
  obtain ⟨tail, eq⟩ := staged_header_prefix sc inv
  have h := (List.append_eq_nil_iff.mp (eq.trans clean)).1
  intro read
  exact (cleanOwnedHeader (TCtx.of sc inv)).run {} h x mem owned b u (by
    change formTy sc none sc.d.site x.ty = _
    simp only [formTy, read])

private def ParameterOK (cx : TCtx) (p : Modules.Param) : Prop :=
  ∀ t, formTy cx.sc none cx.sc.d.site p.ty = .ok t → argumentForms cx.inv t = []

private theorem cleanParameter {cx : TCtx} {p : Modules.Param} {m : TM α}
    (h : ∀ t, formTy cx.sc none cx.sc.d.site p.ty = .ok t → Clean m (argumentForms cx.inv t = [])) :
    Clean m (ParameterOK cx p) :=
  ⟨fun s empty t ok => (h t ok).run s empty⟩

private theorem cleanParameterRejections (cx : TCtx) (pos : Option String) (root : Nat)
    (w : Modules.TyW) (t : Ty)
    {b : β} {f : Modules.Rejection → β → TM (ForInStep β)}
    (g : ∀ x y, Grows (f x y)) (reject : ∀ x y, Clean (f x y) False) :
    Clean (forIn (headerType8Faults cx.sc cx.inv pos root cx.sc.d.site w t) b f) (argumentForms cx.inv t = []) := by
  constructor
  intro s empty
  exact arguments_of_type8 (type8_of_header ((cleanEmitLoop g reject).run s empty))

set_option maxHeartbeats 800000 in
private theorem cleanParameters (cx : TCtx) :
    Clean (headerFaults cx) (∀ p ∈ cx.sc.d.header.params, ParameterOK cx p) ∧
    Clean (headerFaults cx) (∀ p ∈ cx.sc.d.header.results, ParameterOK cx p) := by
  unfold headerFaults
  refine ⟨cleanLeft ?_ (fun _ => by repeat' first | with_reducible exact growsForm | grow_step),
    cleanRight fun _ => cleanLeft ?_ (fun _ => by
      repeat' first | with_reducible exact growsForm | grow_step)⟩
  all_goals
    refine cleanIndexed (cleanLoop (P := fun y : Nat × Modules.Param => ParameterOK cx y.2) ?_ ?_ ?_)
    · intro p b
      repeat' first | with_reducible exact growsForm | grow_step
    · intro p b
      repeat' first
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible exact returnsPure ⟨_, rfl⟩
        | dsimp only
        | split
    · intro p b
      refine cleanParameter fun ty ok => ?_
      simp only [TCtx.form, ok, pure_bind]
      first
      | refine cleanLeft (cleanParameterRejections cx _ _ _ ty ?_ ?_) (fun _ => growsPure _)
      | refine cleanParameterRejections cx _ _ _ ty ?_ ?_
      · intro r y
        repeat' grow_step
      · intro r y
        exact cleanLeft cleanEmit (fun _ => growsPure _)

theorem parameter_forms {sc : NameScope} {inv : Inventory} (clean : (typeDecl sc inv).1 = [])
    {p : Modules.Param} (mem : p ∈ sc.d.header.params ++ sc.d.header.results)
    {t : Ty} (read : formTy sc none sc.d.site p.ty = .ok t) : argumentForms inv t = [] := by
  obtain ⟨tail, eq⟩ := staged_header_prefix sc inv
  have h := (List.append_eq_nil_iff.mp (eq.trans clean)).1
  obtain ⟨params, results⟩ := cleanParameters (TCtx.of sc inv)
  rcases List.mem_append.mp mem with hp | hp
  · exact params.run {} h p hp t read
  · exact results.run {} h p hp t read

theorem field_forms {sc : NameScope} {inv : Inventory} (clean : (typeDecl sc inv).1 = [])
    {fl : FieldView} (mem : fl ∈ sc.d.fields) {t : Ty} (read : formTy sc none fl.site fl.ty = .ok t) :
    noPlaceForms inv t = [] := by
  obtain ⟨tail, eq⟩ := staged_header_prefix sc inv
  have h := (List.append_eq_nil_iff.mp (eq.trans clean)).1
  exact (cleanHeader (TCtx.of sc inv)).run {} h fl mem t read

/-! ## Elaborations whose failure typing reports -/

/-- An elaboration that typing would report fails with no rejection. -/
def NoReport (cx : TCtx) (pt : Point) (site : Modules.Site) (t : Modules.TyW) : Prop :=
  ∀ r, formTy cx.sc pt site t ≠ .error (some r)

/-- Every type `headerFaults` elaborates, at the site it elaborates it. -/
def HeaderElabs (cx : TCtx) : Prop :=
  (∀ x ∈ cx.sc.d.header.params, NoReport cx none cx.sc.d.site x.ty) ∧
  (∀ x ∈ cx.sc.d.header.results, NoReport cx none cx.sc.d.site x.ty) ∧
  (∀ f ∈ cx.sc.d.fields, NoReport cx none f.site f.ty) ∧
  ∀ root ∈ headerTypeRoots cx.sc.d, NoReport cx none root.1 root.2

private theorem cleanElab (cx : TCtx) (pt : Point) (site : Modules.Site) (t : Modules.TyW) :
    Clean (cx.form pt site t) (NoReport cx pt site t) := by
  constructor
  intro s empty r eq
  simp only [TCtx.form, eq] at empty
  exact (cleanLeft cleanEmit (fun _ => growsPure _)).run s empty

private theorem cleanBoth {m : TM α} {f : α → TM β} {P Q : Prop}
    (h : Clean m P) (k : ∀ a, Clean (f a) Q) (g : ∀ a, Grows (f a)) : Clean (m >>= f) (P ∧ Q) :=
  ⟨fun s empty => ⟨(cleanLeft h g).run s empty, (cleanRight k).run s empty⟩⟩

/-- A loop whose body starts by elaborating the type of its element. -/
local macro "elab_loop" : tactic => `(tactic| (
  first | refine cleanIndexed (cleanLoop ?_ ?_ ?_) | refine cleanLoop ?_ ?_ ?_
  · intro _ _
    repeat' first | with_reducible exact growsForm | grow_step
  · intro _ _
    repeat' first
      | with_reducible refine returnsAfter (fun _ => ?_)
      | with_reducible exact returnsPure ⟨_, rfl⟩
      | dsimp only
      | split
  · intro _ _
    exact cleanLeft (cleanElab _ _ _ _) (fun _ => by
      repeat' first | with_reducible exact growsForm | grow_step)))

set_option maxHeartbeats 800000 in
private theorem cleanElabs (cx : TCtx) : Clean (headerFaults cx) (HeaderElabs cx) := by
  unfold headerFaults HeaderElabs
  refine cleanBoth ?_ (fun _ => cleanBoth ?_ (fun _ => cleanBoth ?_ (fun _ => ?_) ?_) ?_) ?_
  · elab_loop
  · elab_loop
  · elab_loop
  · first
    | elab_loop
    | (refine cleanLeft ?_ (fun _ => growsPure _); elab_loop)
  all_goals
    intro _
    repeat' first | with_reducible exact growsForm | grow_step

/-! ## TYPE-8 at all argument depths -/

mutual
private theorem noRun (inv : Inventory) (t : Ty) (empty : noPlaceForms inv t = []) :
    ∀ x ∈ t.withArgs, ∀ p e, ¬ x.beq (.run p e) = true := by
  cases t with
  | run p e => simp [noPlaceForms] at empty
  | named d ts cs fs =>
    rw [noPlaceForms] at empty
    intro x hx p e
    rw [Ty.withArgs] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [Ty.beq]
    · exact noRunList inv ts (List.append_eq_nil_iff.mp empty).2 x hx p e
  | _ => simp [Ty.withArgs, Ty.beq]

private theorem noRunList (inv : Inventory) (ts : List Ty) (empty : noPlaceFormsList inv ts = []) :
    ∀ x ∈ Ty.withArgsList ts, ∀ p e, ¬ x.beq (.run p e) = true := by
  cases ts with
  | nil => simp [Ty.withArgsList]
  | cons t ts =>
    rw [noPlaceFormsList] at empty
    obtain ⟨h, hs⟩ := List.append_eq_nil_iff.mp empty
    intro x hx p e
    rw [Ty.withArgsList] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact noRun inv t h x hx p e
    · exact noRunList inv ts hs x hx p e
end

/-! ## TYPE-6 separates the keys of declarations made together -/

private abbrev Key := String × Point × ScopeKey
private abbrev Locals := List (Key × LocalTy)
private abbrev Binds := List (String × String)

private def valueKey (l : LocalDecl) : Option Key :=
  if l.cls = .value then some (l.name, l.point, l.scope) else none

private theorem noRedeclaration {pr l3 stmts decls ls i l}
    (ok : localCondition pr l3 stmts decls ls i l = none) :
    redeclaredLocal (ls.take i) l = none := by
  cases eq : redeclaredLocal (ls.take i) l with
  | none => rfl
  | some x =>
    unfold localCondition at ok
    simp only [eq] at ok
    repeat' first | contradiction | split at ok

private theorem indexedAt (pre : List α) (x : α) (post : List α) :
    (pre.length, x) ∈ indexed (pre ++ x :: post) := by
  apply List.mem_iff_getElem.mpr
  refine ⟨pre.length, by simp [indexed], ?_⟩
  simp [indexed, List.getElem_zip, List.getElem_append_right]

/-- A repeated key puts the first declaration in the prefix searched for
the second, whether or not the two declarations themselves are equal. -/
private theorem nodupOfFresh {f : α → Option β} {xs : List α}
    (fresh : ∀ pre x post, xs = pre ++ x :: post →
      ∀ k, f x = some k → k ∉ pre.filterMap f) : (xs.filterMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (by
      intro pre y post eq k hy mem
      obtain ⟨z, hz, h⟩ := List.mem_filterMap.mp mem
      exact fresh (x :: pre) y post (congrArg (x :: ·) eq) k hy
        (List.mem_filterMap.mpr ⟨z, List.mem_cons_of_mem _ hz, h⟩))
    cases hx : f x with
    | none => simpa [List.filterMap_cons, hx] using tail
    | some k =>
      simp only [List.filterMap_cons, hx, List.nodup_cons]
      refine ⟨?_, tail⟩
      intro mem
      obtain ⟨y, hy, eq⟩ := List.mem_filterMap.mp mem
      obtain ⟨pre, post, splitAt⟩ := List.append_of_mem hy
      exact fresh (x :: pre) y post (congrArg (x :: ·) splitAt) k eq
        (List.mem_filterMap.mpr ⟨x, List.mem_cons_self, hx⟩)

private def keys (xs : List LocalName) : List Key :=
  xs.filterMap (fun l => valueKey l.decl)

/-- TYPE-6 rules out repeated keys whenever equal keys would trigger
the same-scope redeclaration check. -/
theorem uniqueLocalKeys {sc inv} (checked : L3.CheckedScope sc inv)
    (key : LocalDecl → Option β)
    (collide : ∀ a b k, key a = some k → key b = some k →
      (a.name == b.name && a.scope == b.scope && competes a.cls b.cls false) = true) :
    (sc.d.localDecls.filterMap fun l => key l.decl).Nodup := by
  have ok := checked.2.2.2.1
  unfold recordLocalFaults at ok
  have all := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ok).2
  suffices h : ((localsOf sc.d).filterMap key).Nodup by
    simpa only [localsOf, List.filterMap_map, Function.comp_def] using h
  apply nodupOfFresh
  intro pre l post eq k hl mem
  obtain ⟨a, ha, ka⟩ := List.mem_filterMap.mp mem
  have atIndex := indexedAt pre l post
  rw [eq] at all
  have absent := noRedeclaration (all _ atIndex)
  rw [List.take_left, redeclaredLocal] at absent
  have miss := List.find?_eq_none.mp absent a ha
  rw [collide a l k ka hl] at miss
  simp at miss

private theorem uniqueNames {sc inv} (checked : L3.CheckedScope sc inv) :
    (keys sc.d.localDecls).Nodup := by
  apply uniqueLocalKeys checked valueKey
  intro a l k ka hl
  unfold valueKey at hl ka
  split at hl <;> try contradiction
  split at ka <;> try contradiction
  rename_i cl ca
  have same := Option.some.inj (ka.trans hl.symm)
  simp only [Prod.mk.injEq] at same
  obtain ⟨name, _, scope⟩ := same
  simp [name, scope, ca, cl, show competes .value .value false = true by rfl]

private theorem keysAppend (l r : List LocalName) :
    keys (l ++ r) = keys l ++ keys r := by simp only [keys, List.filterMap_append]

private theorem keysMap (xs : List α) (f : α → LocalName) (g : α → Key)
    (h : ∀ x, valueKey (f x).decl = some (g x)) : keys (xs.map f) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keys at ih ⊢
    simp only [List.map_cons, List.filterMap_cons, h, ih]

private theorem keysNumbered (xs : List α) (f : Nat × α → LocalName) (g : α → Key)
    (h : ∀ i x, valueKey (f (i, x)).decl = some (g x)) :
    keys ((indexed xs).map f) = xs.map g := by
  rw [keysMap _ _ (fun p => g p.2) (by rintro ⟨i, x⟩; exact h i x)]
  unfold indexed
  rw [List.range_eq_range']
  generalize 0 = n
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons, List.map_cons, ih]

private theorem keysFlatMap (xs : List α) (f : α → List LocalName) (g : α → List Key)
    (h : ∀ x, keys (f x) = g x) : keys (xs.flatMap f) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.flatMap_cons, keysAppend, h, ih]

private theorem uniquePart {xs : List α} {f : α → List LocalName} {x : α}
    (h : (keys (xs.flatMap f)).Nodup) (mem : x ∈ xs) : (keys (f x)).Nodup := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  rw [List.flatMap_append, List.flatMap_cons, keysAppend, keysAppend] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).1

private theorem uniqueOfKeys {xs : List LocalName} {ks : List Key}
    (h : (keys xs).Nodup) (eq : keys xs = ks) : ks.Nodup := eq ▸ h

private def blockKey (i : Nat) (scope : List Nat) (x : String) : Key :=
  (x, some i, .block scope)

private def fieldKeys (i : Nat) (scope : List Nat) (bs : Binds) : List Key :=
  bs.map fun p => blockKey i scope p.2

private def armKeys (i : Nat) (scope : List Nat) (a : ArmW) : List Key :=
  match a.head with
  | .variant _ bs _ => fieldKeys i (scope ++ [a.inner]) bs
  | _ => []

/-- Only the forms that can introduce several locals need a within-statement
uniqueness proof. A match includes all arms, each with its own block. -/
private def groupKeys (i : Nat) (s : StmtW) : List Key :=
  match s.kind with
  | .letList xs _ => xs.map (blockKey i s.scope)
  | .letDestr _ _ bs _ _ _ => fieldKeys i s.scope bs
  | .atomicS hs inner => hs.map fun h => blockKey i (s.scope ++ [inner]) h.name
  | .matchS _ arms => arms.flatMap (armKeys i s.scope)
  | _ => []

private theorem uniqueHeader {sc inv} (checked : L3.CheckedScope sc inv) :
    ((headerTy sc).map Prod.fst).Nodup := by
  have h := uniqueNames checked
  unfold Modules.DeclView.localDecls at h
  simp only [keysAppend, List.append_assoc] at h
  simp only [List.nodup_append] at h
  have ps := h.2.1.2.1.1
  unfold headerTy
  rw [List.map_map]
  refine uniqueOfKeys ps ?_
  apply keysMap
  intro x
  rfl

private theorem uniqueGroup {sc inv} (checked : L3.CheckedScope sc inv)
    {i : Nat} {s : StmtW} (mem : (i, s) ∈ indexed sc.d.stmts) : (groupKeys i s).Nodup := by
  have h := uniqueNames checked
  unfold Modules.DeclView.localDecls at h
  simp only [keysAppend, List.append_assoc] at h
  simp only [List.nodup_append] at h
  have part := uniquePart h.2.1.2.1.2.1.2.1.2.1 mem
  dsimp only at part
  unfold groupKeys
  cases kind : s.kind <;> try exact List.nodup_nil
  case letList xs c =>
    rw [kind] at part
    refine uniqueOfKeys part ?_
    apply keysMap
    intro x
    rfl
  case letDestr q bare bs rest src moved =>
    rw [kind] at part
    refine uniqueOfKeys part ?_
    apply keysNumbered
    rintro _ ⟨_, _⟩
    rfl
  case atomicS hs inner =>
    rw [kind] at part
    refine uniqueOfKeys part ?_
    apply keysMap
    intro h
    rfl
  case matchS e arms =>
    rw [kind] at part
    refine uniqueOfKeys part ?_
    apply keysFlatMap
    intro a
    unfold armKeys
    cases a.head <;> try rfl
    apply keysNumbered
    rintro _ ⟨_, _⟩
    rfl

/-! ## The keys typing actually adds

A failed lookup may omit a binder. A sublist keeps both order and
multiplicity, so it transfers the uniqueness proved above.
-/

private theorem atomicKeys {cx i scope hs} :
    Returns (atomicTy cx i scope hs)
      (fun ls => List.Sublist (ls.map Prod.fst) (hs.map fun h => blockKey i scope h.name)) := by
  induction hs with
  | nil => rw [atomicTy]; exact returnsPure (by simp)
  | cons h hs ih =>
    rw [atomicTy]
    refine returnsAfter fun m => returnsBind ih fun rest sub => ?_
    split
    · exact returnsPure (List.Sublist.cons_cons _ sub)
    · exact returnsPure (List.Sublist.cons _ sub)

private theorem listKeys (i : Nat) (scope : List Nat) (xs : List String) (ms : List MT) :
    List.Sublist
      (((xs.zip ms).map fun (x, mt) => (blockKey i scope x, ({ mt } : LocalTy))).map Prod.fst)
      (xs.map (blockKey i scope)) := by
  induction xs generalizing ms with
  | nil => simp
  | cons x xs ih =>
    cases ms with
    | nil => simp
    | cons m ms => exact List.Sublist.cons_cons _ (ih ms)

private theorem filteredKeys {i : Nat} {scope : List Nat} {bs : Binds}
    {f : String × String → Option (Key × LocalTy)}
    (h : ∀ fld b v, f (fld, b) = some v → v.1 = blockKey i scope b) :
    List.Sublist ((bs.filterMap f).map Prod.fst) (fieldKeys i scope bs) := by
  unfold fieldKeys
  induction bs with
  | nil => simp
  | cons p bs ih =>
    obtain ⟨fld, b⟩ := p
    rw [List.filterMap_cons, List.map_cons]
    cases eq : f (fld, b) with
    | none => exact List.Sublist.cons _ ih
    | some v =>
      simp only [List.map_cons, h fld b v eq]
      exact List.Sublist.cons_cons _ ih

set_option maxHeartbeats 500000 in
private theorem destrKeys {cx i scope site q bs rest src} :
    Returns (destrTy cx i scope site q bs rest src)
      (fun ls => List.Sublist (ls.map Prod.fst) (fieldKeys i scope bs)) := by
  unfold destrTy
  repeat' first
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact List.nil_sublist _
    | apply filteredKeys
    | dsimp only
    | split
  intro fld b v eq
  obtain ⟨field, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  rfl

abbrev Next (P : β → Prop) : ForInStep β → Prop
  | .yield y => P y
  | .done _ => False

theorem returnsYield {m : TM β} {P : β → Prop} (h : Returns m P) :
    Returns (m >>= fun y => pure (ForInStep.yield y)) (Next P) :=
  returnsBind h fun _ hy => returnsPure hy

/-- What each step of a loop keeps, its result has. -/
theorem returnsLoop {xs : List α} {start : β} {f : α → β → TM (ForInStep β)} {P : β → Prop}
    (init : P start) (step : ∀ x ∈ xs, ∀ y, P y → Returns (f x y) (Next P)) :
    Returns (forIn xs start f) P := by
  induction xs generalizing start with
  | nil => rw [List.forIn_nil]; exact returnsPure init
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine returnsBind (step x List.mem_cons_self start init) fun r hr => ?_
    cases r with
    | done => exact False.elim hr
    | yield y => exact ih hr fun a ha => step a (List.mem_cons_of_mem _ ha)

/-- The inner pass over fields and the outer pass over arms both append
a subsequence to the keys their accumulator already holds. -/
private def Adds (before : Locals) (ks : List Key) (after : Locals) : Prop :=
  ∃ more, List.Sublist more ks ∧ after.map Prod.fst = before.map Prod.fst ++ more

private theorem addsNone {before ks} : Adds before ks before :=
  ⟨[], List.nil_sublist _, (List.append_nil _).symm⟩

private theorem addsOne {before k v} : Adds before [k] (before ++ [(k, v)]) :=
  ⟨[k], by simp, by simp⟩

private theorem addsLoop {xs : List α} {start : Locals} {ks : α → List Key}
    {f : α → Locals → TM (ForInStep Locals)}
    (step : ∀ x acc, Returns (f x acc) (Next (Adds acc (ks x)))) :
    Returns (forIn xs start f) (Adds start (xs.flatMap ks)) := by
  induction xs generalizing start with
  | nil => rw [List.forIn_nil]; exact returnsPure addsNone
  | cons x xs ih =>
    rw [List.forIn_cons, List.flatMap_cons]
    refine returnsBind (step x start) fun r hr => ?_
    cases r with
    | done => exact False.elim hr
    | yield mid =>
      obtain ⟨firstKeys, firstSub, firstEq⟩ := hr
      constructor
      intro s
      obtain ⟨rest, restSub, restEq⟩ := (ih (start := mid)).run s
      refine ⟨firstKeys ++ rest, firstSub.append restSub, ?_⟩
      rw [← List.append_assoc, ← firstEq]
      exact restEq

private theorem addsFields {i scope} {bs : Binds} {start : Locals}
    {f : String × String → Locals → TM (ForInStep Locals)}
    (step : ∀ fld b acc, Returns (f (fld, b) acc) (Next (Adds acc [blockKey i scope b]))) :
    Returns (forIn bs start f) (Adds start (fieldKeys i scope bs)) := by
  have eq : fieldKeys i scope bs = bs.flatMap (fun p => [blockKey i scope p.2]) := by
    unfold fieldKeys
    induction bs with
    | nil => rfl
    | cons p bs ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
  rw [eq]
  apply addsLoop
  rintro ⟨fld, b⟩ acc
  exact step fld b acc

private theorem addsArms {i scope} {arms : List ArmW} {start : Locals}
    {f : ArmW → Locals → TM (ForInStep Locals)}
    (step : ∀ a acc, Returns (f a acc) (Next (Adds acc (armKeys i scope a)))) :
    Returns (forIn arms start f) (Adds start (arms.flatMap (armKeys i scope))) :=
  addsLoop step

local syntax "add_step" : tactic
local macro_rules
  | `(tactic| add_step) => `(tactic| first
      | with_reducible refine returnsYield ?_
      | with_reducible exact returnsPure addsNone
      | with_reducible exact returnsPure addsOne
      | with_reducible refine returnsAfter (fun _ => ?_)
      | dsimp only
      | split)

set_option maxHeartbeats 1000000 in
private theorem matchKeys {cx i scope e arms} :
    Returns (matchTy cx i scope e arms)
      (fun ls => List.Sublist (ls.map Prod.fst) (arms.flatMap (armKeys i scope))) := by
  suffices h : Returns (matchTy cx i scope e arms) (Adds [] (arms.flatMap (armKeys i scope))) by
    constructor
    intro s
    obtain ⟨ks, sub, eq⟩ := h.run s
    rw [eq]
    exact sub
  unfold matchTy
  try simp only [bind_pure]
  repeat' first
    | (with_reducible apply addsArms
       intro a acc
       unfold armKeys
       cases a.head)
    | (with_reducible apply addsFields
       intro fld b prior)
    | add_step

/-! ## The statement pass

At the start of statement i, every point in the context or in the pending
value initializers precedes i. The header has no statement point. -/

private abbrev Pending := List (List Nat × String × Point × List Nat)

private def Earlier (i : Nat) (pt : Point) : Prop :=
  ∀ j, pt = some j → j < i

private structure Good (i : Nat) (cx : TCtx) (pending : Pending) : Prop where
  unique : (cx.locals.map Prod.fst).Nodup
  old : ∀ k ∈ cx.locals.map Prod.fst, Earlier i k.2.1
  waiting : ∀ p ∈ pending, ∃ j, p.2.2.1 = some j ∧ j < i

private theorem initial {sc inv} (h : L3.CheckedScope sc inv) :
    Good 0 (TCtx.of sc inv) [] := by
  refine ⟨uniqueHeader h, ?_, by simp⟩
  intro k hk
  change k ∈ (headerTy sc).map Prod.fst at hk
  rw [headerTy, List.map_map] at hk
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
  intro j eq
  cases eq

private theorem absentKey {k : Key} {xs : Locals} (h : (xs.lookup k).isNone = true) :
    k ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨key, val⟩ := a
    rw [List.lookup_cons] at h
    by_cases same : k = key
    · subst key
      simp at h
    · have ne : (k == key) = false := by simp [same]
      rw [ne] at h
      intro mem
      exact (List.mem_cons.mp mem).elim same (ih h)

private theorem groupPoint (i : Nat) (s : StmtW) :
    ∀ k ∈ groupKeys i s, k.2.1 = some i := by
  unfold groupKeys
  cases s.kind <;> intro k mem <;> try solve | cases mem
  case letList =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  case letDestr =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  case atomicS =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  case matchS =>
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp mem
    unfold armKeys at ha
    cases eq : a.head <;> rw [eq] at ha <;> try solve | cases ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rfl

namespace Good

variable {i : Nat} {cx : TCtx} {p : Pending}

private theorem keep (h : Good i cx p) : Good (i + 1) cx p := by
  refine ⟨h.unique, fun k hk j hj => Nat.lt_succ_of_lt (h.old k hk j hj), ?_⟩
  intro x hx
  obtain ⟨j, eq, lt⟩ := h.waiting x hx
  exact ⟨j, eq, Nat.lt_succ_of_lt lt⟩

private theorem pending (h : Good i cx p) (path x scope) :
    Good (i + 1) cx (p ++ [(path, x, some i, scope)]) := by
  refine ⟨h.unique, h.keep.old, ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact h.keep.waiting v hv
  · obtain rfl := List.mem_singleton.mp hv
    exact ⟨i, rfl, Nat.lt_succ_self _⟩

private theorem append (h : Good i cx p) {ls : Locals}
    (nd : (ls.map Prod.fst).Nodup)
    (fresh : ∀ k ∈ ls.map Prod.fst, k ∉ cx.locals.map Prod.fst)
    (before : ∀ k ∈ ls.map Prod.fst, Earlier (i + 1) k.2.1) :
    Good (i + 1) { cx with locals := cx.locals ++ ls } p := by
  refine ⟨?_, ?_, h.keep.waiting⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨h.unique, nd, fun a ha b hb eq => fresh b hb (eq ▸ ha)⟩
  · intro k hk
    rw [List.map_append] at hk
    exact (List.mem_append.mp hk).elim (h.keep.old k) (before k)

private theorem current (h : Good i cx p) {ls : Locals} {ks : List Key}
    (nd : ks.Nodup) (point : ∀ k ∈ ks, k.2.1 = some i)
    (sub : List.Sublist (ls.map Prod.fst) ks) :
    Good (i + 1) { cx with locals := cx.locals ++ ls } p := by
  apply h.append (List.Pairwise.sublist sub nd)
  · intro k hk prev
    exact Nat.lt_irrefl i (h.old k prev i (point k (sub.subset hk)))
  · intro k hk j eq
    rw [point k (sub.subset hk)] at eq
    cases eq
    exact Nat.lt_succ_self _

private theorem one (h : Good i cx p) (x scope v) :
    Good (i + 1) { cx with locals := cx.locals ++ [((x, some i, scope), v)] } p := by
  apply h.current (ks := [(x, some i, scope)]) (by simp) _ (by simp)
  simp

/-- A delivery fills a key from an earlier statement. The lookup prevents
two deliveries from appending the same key. -/
private theorem delivery (h : Good i cx p) {scope path x pt sc v}
    (sel : (p.filter fun a => a.1.isPrefixOf scope).getLast? = some (path, x, pt, sc))
    (miss : (cx.locals.lookup (x, pt, .block sc)).isNone = true) :
    Good (i + 1) { cx with locals := cx.locals ++ [((x, pt, .block sc), v)] } p := by
  have mem : (path, x, pt, sc) ∈ p := by
    obtain ⟨pre, last⟩ := List.getLast?_eq_some_iff.mp sel
    have hm : (path, x, pt, sc) ∈ p.filter (fun a => a.1.isPrefixOf scope) := by
      rw [last]
      simp
    exact (List.mem_filter.mp hm).1
  obtain ⟨j, eq, lt⟩ := h.keep.waiting _ mem
  apply h.append (by simp)
  · intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact absentKey miss
  · intro k hk n en
    obtain rfl := List.mem_singleton.mp hk
    have e : j = n := Option.some.inj (eq.symm.trans en)
    exact e ▸ lt

end Good

private abbrev Acc := TCtx × Pending

private def AtIndex (i : Nat) (acc : Acc) : Prop := Good i acc.1 acc.2

private theorem scanFrom {xs : List StmtW} {start : Acc} {n : Nat}
    {f : Nat × StmtW → Acc → TM (ForInStep Acc)}
    (h : AtIndex n start)
    (step : ∀ i s, (i, s) ∈ (List.range' n xs.length).zip xs →
      ∀ acc, AtIndex i acc → Returns (f (i, s) acc) (Next (AtIndex (i + 1)))) :
    Returns (forIn ((List.range' n xs.length).zip xs) start f) (AtIndex (n + xs.length)) := by
  induction xs generalizing n start with
  | nil =>
    change Returns (forIn ([] : List (Nat × StmtW)) start f) (AtIndex n)
    rw [List.forIn_nil]
    exact returnsPure h
  | cons s xs ih =>
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons] at step ⊢
    rw [List.forIn_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]
    refine returnsBind (step n s List.mem_cons_self start h) fun r hr => ?_
    cases r with
    | done => exact False.elim hr
    | yield mid =>
      apply ih (start := mid) (n := n + 1) hr
      exact fun i t mem => step i t (List.mem_cons_of_mem _ mem)

private theorem bodyLoop {sc inv} {f : Nat × StmtW → Acc → TM (ForInStep Acc)}
    (checked : L3.CheckedScope sc inv)
    (step : ∀ i s, (i, s) ∈ indexed sc.d.stmts → ∀ cx p, Good i cx p →
      Returns (f (i, s) (cx, p)) (Next (AtIndex (i + 1)))) :
    Returns (forIn (indexed sc.d.stmts) (TCtx.of sc inv, []) f)
      (fun acc => (acc.1.locals.map Prod.fst).Nodup) := by
  unfold indexed at step ⊢
  rw [List.range_eq_range'] at step ⊢
  have run := scanFrom (xs := sc.d.stmts) (f := f) (n := 0) (start := (TCtx.of sc inv, []))
    (initial checked) (by
      rintro i s mem ⟨cx, p⟩ h
      exact step i s mem cx p h)
  exact ⟨fun s => Good.unique (run.run s)⟩

set_option maxHeartbeats 1800000 in
private theorem uniqueBody {sc inv} (checked : L3.CheckedScope sc inv) :
    Returns (bodyTy (TCtx.of sc inv)) (fun cx => (cx.locals.map Prod.fst).Nodup) := by
  unfold bodyTy
  refine returnsBind (bodyLoop checked ?_) ?_
  · intro i s mem cx p good
    have nd := uniqueGroup checked mem
    have point := groupPoint i s
    unfold groupKeys at nd point
    dsimp only
    refine returnsAfter fun _ => ?_
    cases kind : s.kind <;> rw [kind] at nd point
    all_goals repeat' first
      | with_reducible refine returnsYield ?_
      | with_reducible refine returnsBind destrKeys (fun ls sub => ?_)
      | with_reducible refine returnsBind atomicKeys (fun ls sub => ?_)
      | with_reducible refine returnsBind matchKeys (fun ls sub => ?_)
      | with_reducible refine returnsAfter (fun _ => ?_)
      | with_reducible refine returnsPure ?_
      | exact good.keep
      | exact good.pending _ _ _
      | exact good.one _ _ _
      | exact good.current nd point (listKeys _ _ _ _)
      | (apply good.current nd point; assumption)
      | (apply good.delivery <;> assumption)
      | dsimp only [Next, AtIndex]
      | split
  · rintro ⟨cx, p⟩ h
    exact returnsPure h

private theorem functional {xs : Locals} {k : Key} {a b : LocalTy}
    (nd : (xs.map Prod.fst).Nodup) (ha : (k, a) ∈ xs) (hb : (k, b) ∈ xs) : a = b := by
  induction xs with
  | nil => cases ha
  | cons kv xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with ea | ma <;> rcases List.mem_cons.mp hb with eb | mb
    · exact congrArg Prod.snd (ea.trans eb.symm)
    · subst kv
      exact (nd.1 (List.mem_map.mpr ⟨_, mb, rfl⟩)).elim
    · subst kv
      exact (nd.1 (List.mem_map.mpr ⟨_, ma, rfl⟩)).elim
    · exact ih nd.2 ma mb

/-! ## Reports at a written call

The walk changes the locals and pending binders. It preserves the scope
and inventory. A rejection that a call emits in every local context
therefore survives the remaining expressions and statements. -/

open Modules (CallW ExprW)

theorem call_iff (s : StmtW) (c : CallW) : c ∈ s.calls ↔ ExprW.call c ∈ s.exprs := by
  let calls : ExprW → List CallW := fun
    | .call x => [x]
    | _ => []
  have eq : s.calls = s.exprs.flatMap calls := by
    unfold Modules.StmtW.calls Modules.StmtW.exprs
    cases s.kind <;> simp [calls] <;> first
      | rfl
      | (congr 1; funext x; cases x <;> rfl)
      | (split <;> rfl)
  rw [eq, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, get⟩
    cases e <;> simp [calls] at get
    subst_vars
    exact he
  · exact fun he => ⟨.call c, he, List.mem_cons_self⟩

structure Reports (m : TM α) (bad : Staged) : Prop where
  run : ∀ s, bad ∈ (m.run s).2.staged

variable {bad : Staged}

private theorem retain {m : TM α} (g : Grows m) {s : TState} (h : bad ∈ s.staged) :
    bad ∈ (m.run s).2.staged := by
  obtain ⟨_, eq⟩ := g.run s
  rw [← eq]
  exact List.mem_append_left _ h

theorem operands_retain {cx pt args} {s : TState} (h : bad ∈ s.staged) :
    bad ∈ ((checkOperands cx pt args).run s).2.staged :=
  retain growsOperands h

theorem args_retain {cx pt ps row args} {s : TState} (h : bad ∈ s.staged) :
    bad ∈ ((checkArgs cx pt ps row args).run s).2.staged :=
  retain growsArgs h

private theorem reportsLeft {m : TM α} {f : α → TM β}
    (h : Reports m bad) (g : ∀ a, Grows (f a)) : Reports (m >>= f) bad :=
  ⟨fun s => retain (s := (m.run s).2) (g (m.run s).1) (h.run s)⟩

/-- The check of a written variant keeps what the construction reports. -/
theorem reportsConstruction {cx pt c id v} (h : Reports (constructedTy cx pt c id v) bad) :
    Reports (constructionTy cx pt c id v) bad := by
  unfold constructionTy
  refine reportsLeft h fun _ => ?_
  repeat' first
    | with_reducible exact growsOperands
    | grow_step

theorem reportsAfter {m : TM α} {f : α → TM β} {P : α → Prop}
    (h : Returns m P) (k : ∀ a, P a → Reports (f a) bad) : Reports (m >>= f) bad :=
  ⟨fun s => (k _ (h.run s)).run (m.run s).2⟩

private theorem reportsDiscard {m : TM α} (h : Reports m bad) : Reports (discard m) bad :=
  ⟨fun s => h.run s⟩

private theorem reportsLoop {xs : List α} {x : α} {b : β} {P : β → Prop}
    {f : α → β → TM (ForInStep β)}
    (mem : x ∈ xs) (start : P b) (g : ∀ a y, Grows (f a y))
    (next : ∀ a y, P y → Returns (f a y) (Next P))
    (hit : ∀ y, P y → Reports (f x y) bad) :
    Reports (forIn xs b f) bad := by
  induction xs generalizing b with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.forIn_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · refine reportsLeft (hit b start) ?_
      rintro (_ | _)
      · exact growsPure _
      · exact growsLoop _ _ g
    · refine reportsAfter (next a b start) ?_
      rintro (_ | y) cont
      · exact False.elim cont
      · exact ih (b := y) later cont

private theorem reportsExpr {cx pt c} (hit : Reports (callTy cx pt c) bad) :
    Reports (exprTy cx pt (.call c)) bad := by
  rw [exprTy]
  refine reportsLeft hit (fun _ => ?_)
  repeat' grow_step

private theorem reportsBinders {cx pt c xs} (hit : Reports (callTy cx pt c) bad) :
    Reports (binderListTy cx pt xs c) bad := by
  unfold binderListTy
  refine reportsLeft hit (fun _ => ?_)
  repeat' grow_step

private theorem reportsAssign {cx pt c t live} (hit : Reports (callTy cx pt c) bad) :
    Reports (assignTy cx pt t (.call c) live) bad := by
  unfold assignTy
  refine reportsLeft (reportsExpr hit) (fun _ => ?_)
  repeat' first
    | with_reducible exact growsPlace
    | with_reducible exact growsExpect
    | grow_step

private theorem reportsMatch {cx i c scope arms} (hit : Reports (callTy cx (some i) c) bad) :
    Reports (matchTy cx i scope (.call c) arms) bad := by
  unfold matchTy
  refine reportsLeft (reportsExpr hit) (fun _ => ?_)
  repeat' first
    | with_reducible exact growsArmName
    | grow_step

private def Same (sc : NameScope) (inv : Inventory) (acc : Acc) : Prop :=
  acc.1.sc = sc ∧ acc.1.inv = inv

private theorem reportsStatements {sc : NameScope} {inv : Inventory} {i : Nat} {stmt : StmtW}
    {f : Nat × StmtW → Acc → TM (ForInStep Acc)}
    (mem : (i, stmt) ∈ indexed sc.d.stmts)
    (g : ∀ a y, Grows (f a y))
    (step : ∀ j s b ls pending, Returns (f (j, s) (⟨sc, inv, b, ls⟩, pending)) (Next (Same sc inv)))
    (hit : ∀ b ls pending, Reports (f (i, stmt) (⟨sc, inv, b, ls⟩, pending)) bad) :
    Reports (forIn (indexed sc.d.stmts) (TCtx.of sc inv, []) f) bad := by
  refine reportsLoop (P := Same sc inv) mem ⟨rfl, rfl⟩ g ?_ ?_
  · rintro ⟨j, s⟩ ⟨⟨sc', inv', b, ls⟩, pending⟩ same
    change sc' = sc ∧ inv' = inv at same
    obtain ⟨rfl, rfl⟩ := same
    exact step j s b ls pending
  · rintro ⟨⟨sc', inv', b, ls⟩, pending⟩ same
    change sc' = sc ∧ inv' = inv at same
    obtain ⟨rfl, rfl⟩ := same
    exact hit b ls pending

/-- Closes the claim that one statement of `bodyTy`, `s`, keeps `Same`. -/
local macro "keep_context" s:term : tactic => `(tactic| (
  dsimp only
  refine returnsAfter fun _ => ?_
  cases StmtW.kind $s
  all_goals repeat' first
    | with_reducible refine returnsYield ?_
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | exact And.intro rfl rfl
    | dsimp only [Next, Same]
    | split))

set_option maxHeartbeats 1800000 in
/-- The walk of a body adds locals alone: the context it ends in has the
scope and inventory it began with. -/
private theorem bodyContext {sc : NameScope} {inv : Inventory} :
    Returns (bodyTy (TCtx.of sc inv)) (fun cx => cx.sc = sc ∧ cx.inv = inv) := by
  unfold bodyTy
  refine returnsBind (returnsLoop (P := Same sc inv) ⟨rfl, rfl⟩ ?_) ?_
  · rintro ⟨j, s⟩ _ ⟨⟨sc', inv', b, ls⟩, pending⟩ same
    change sc' = sc ∧ inv' = inv at same
    obtain ⟨rfl, rfl⟩ := same
    keep_context s
  · rintro ⟨cx, pending⟩ same
    exact returnsPure same

set_option maxHeartbeats 1800000 in
private theorem reportsBody {sc : NameScope} {inv : Inventory} {i : Nat} {stmt : StmtW} {c : CallW}
    (mem : (i, stmt) ∈ indexed sc.d.stmts) (written : ExprW.call c ∈ stmt.exprs)
    (hit : ∀ b ls, Reports (callTy ⟨sc, inv, b, ls⟩ (some i) c) bad) :
    Reports (bodyTy (TCtx.of sc inv)) bad := by
  unfold bodyTy
  refine reportsLeft (reportsStatements (sc := sc) (inv := inv) mem ?_ ?_ ?_) ?_
  · rintro ⟨j, s⟩ ⟨cx, p⟩
    grow_body
  · intro j s b ls pending
    keep_context s
  · intro b ls pending
    have atCall := hit b ls
    dsimp only
    refine reportsAfter (P := fun _ => True) ⟨fun _ => trivial⟩ fun _ _ => ?_
    cases k : stmt.kind <;> simp [Modules.StmtW.exprs, k] at written
    case ret es =>
      refine reportsLeft ?_ (fun _ => growsPure _)
      refine reportsLoop (P := fun _ => True) written trivial ?_ ?_ ?_
      · exact fun _ _ => growsBind (growsDiscard growsExpr) (fun _ => growsPure _)
      · exact fun _ _ _ => returnsAfter (fun _ => returnsPure True.intro)
      · exact fun _ _ => reportsLeft (reportsDiscard (reportsExpr atCall)) (fun _ => growsPure _)
    all_goals
      cases written
      refine reportsLeft ?_ (fun _ => ?_)
      · first
        | exact atCall
        | exact reportsExpr atCall
        | exact reportsDiscard (reportsExpr atCall)
        | exact reportsAssign atCall
        | exact reportsBinders atCall
        | exact reportsMatch atCall
      · grow_body
  · rintro ⟨cx, pending⟩
    exact growsPure _

theorem writtenCallReport {sc : NameScope} {inv : Inventory} {i : Nat} {c : CallW}
    (written : (i, c) ∈ sc.d.writtenCalls)
    (hit : ∀ b ls, Reports (callTy ⟨sc, inv, b, ls⟩ (some i) c) bad) :
    bad ∈ (typeDecl sc inv).1 := by
  obtain ⟨⟨j, stmt⟩, mem, calls⟩ := List.mem_flatMap.mp written
  obtain ⟨actual, hw, eq⟩ := List.mem_map.mp calls
  cases eq
  exact retain (growsWrites (cx := (typeDeclState sc inv).2))
    ((reportsBody mem ((call_iff _ _).mp hw) hit).run ((headerFaults (TCtx.of sc inv)).run {}).2)

end TypingState

open TypingState

/-- A declaration's typing ends with the inventory it was given. -/
theorem typedInventory (sc : NameScope) (inv : Inventory) : (typeDeclState sc inv).2.inv = inv :=
  (bodyContext.run ((headerFaults (TCtx.of sc inv)).run {}).2).2

/-- One table of the module's inventory answers a declaration's questions as
the summaries of its final context do. -/
theorem declarationPlacements (sc : NameScope) (inv : Inventory) :
    placementReportsIn inv (placeSummaries inv) (type9QuestionsIn sc (typeDeclState sc inv).2 (placeSummaries inv)) =
      placementReports inv (type9Questions sc (typeDeclState sc inv).2) := by
  unfold placementReports type9Questions
  rw [typedInventory]

/-- As `declarationPlacements`, for a function at an instance. -/
theorem instancePlacements (sc : NameScope) (inv : Inventory) (args : Option (List Ty × List CArg × List FnTy)) :
    placementReportsIn inv (placeSummaries inv)
        (declarationQuestions (typeDecl sc inv).2 (placeSummaries inv) args []) =
      placementReports inv (functionQuestions (typeDecl sc inv).2 args) := by
  unfold placementReports functionQuestions
  rw [show (typeDecl sc inv).2.inv = inv from typedInventory sc inv]

/-- A declaration whose typing reports nothing elaborates each header type
without a reportable failure. -/
theorem headerElabs {sc : NameScope} {inv : Inventory} (clean : (typeDecl sc inv).1 = []) :
    HeaderElabs (TCtx.of sc inv) := by
  obtain ⟨tail, eq⟩ := staged_header_prefix sc inv
  have h := (List.append_eq_nil_iff.mp (eq.trans clean)).1
  exact (cleanElabs (TCtx.of sc inv)).run {} h

theorem noReferenceStored : NoReferenceStored := by
  intro sc inv clean fl mem t ok
  exact noRun inv t (field_forms clean mem (by simp only [formTy, ok]))

/-- A declaration with no typing report elaborates none of its fields to a
reported failure. -/
theorem fieldElabReported (sc : NameScope) (inv : Inventory) (clean : (typeDecl sc inv).1 = []) :
    ∀ fl ∈ sc.d.fields, ∀ r, elabTy sc none fl.site fl.ty ≠ .error (some r) := by
  intro fl mem r failed
  exact (headerElabs clean).2.2.1 fl mem r (by
    change formTy sc none fl.site fl.ty = _
    simp only [formTy, failed])

theorem binderTypeFunctional : BinderTypeFunctional := by
  intro sc inv k a b checked _ ha hb
  have nd := (uniqueBody checked).run ((headerFaults (TCtx.of sc inv)).run {}).2
  exact functional nd ha hb

end Kernel
