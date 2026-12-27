import Whitefoot.DescribeProof.EntryCalls
import Whitefoot.DescribeProof.Forms.Start
import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# The row that makes an object is one the code lists (#2011)

A row makes an object where it evaluates a call of a prelude function that makes
one (`sourceRow_created`). The edges of that point then evaluate the call's
argument and name the object, a value of its own (`symEdges_made`), and the
symbolic code lists the argument's value among its objects, at a type
(`created_listed`) [SHARE-1]. A result list's expression has a row and an edge
of its own, so an object made in one is listed too.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code.
-/

namespace Kernel.DescribeProof.ObjectRows

open OwedRows CallEdges EntryCalls
open RootTypes (Each letParts among one_among found_prod valueTy)

/-! ## An expression that makes an object -/

/-- The expression makes an object or a further handle. -/
def Makes (prm : RowParams) (src : Source) (e : Tree) : Prop := (objectOf prm src e).isSome = true

section Expression

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : Tree}

theorem makes_of {x : ObjectOp × List Tree} (h : objectOf prm src e = some x) : Makes prm src e := by
  unfold Makes
  rw [h]
  rfl

/-- It is an unmarked call of a prelude function that makes one. -/
theorem Makes.call (h : Makes prm src e) : ∃ ck op, e.kids = [.node "call" ck] ∧ hasLeaf ck "musttail" = false ∧
    hasLeaf ck "spawn" = false ∧ resolveCall prm src (.node "call" ck) = .object op := by
  unfold Makes objectOf at h
  split at h
  · rename_i ck kids
    split at h
    · cases h
    · rename_i marks
      obtain ⟨tail, plain⟩ : hasLeaf ck "musttail" = false ∧ hasLeaf ck "spawn" = false := by simpa using marks
      split at h
      · rename_i op callee
        exact ⟨ck, op, kids, tail, plain, callee⟩
      · cases h
  · cases h

theorem Makes.undeclared (h : Makes prm src e) : declaredCall? prm sp src e = none := by
  obtain ⟨ck, op, kids, tail, plain, callee⟩ := h.call
  have calls : callOf prm src e = none := by simp [callOf, kids, tail, plain, callee]
  unfold declaredCall?
  rw [calls]
  simp [kids, tail, plain, callee]

theorem Makes.unspawned (h : Makes prm src e) : spawnOf prm src e = none := by
  obtain ⟨ck, op, kids, _, plain, _⟩ := h.call
  unfold spawnOf
  cases call : spawnCall? e with
  | none => rfl
  | some ck' =>
    exfalso
    obtain ⟨kids', marked⟩ := SourceStarts.spawnCall_shape call
    rw [kids] at kids'
    cases kids'
    rw [plain] at marked
    cases marked

theorem Makes.unread (h : Makes prm src e) {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} {name : String} :
    exprActs prm sp src rd truth fuel name e = none := by
  obtain ⟨ck, op, kids, _, _, callee⟩ := h.call
  simp [exprActs, kids, callee]

theorem Makes.dispatched (h : Makes prm src e) : dispatchedExpr e = e := by
  obtain ⟨ck, op, kids, _⟩ := h.call
  simp [dispatchedExpr, scrutineeThrough?, kids]

end Expression

/-! ## The value of an atom has a type -/

section Value

open StateProof.Extend RootTypes

variable {σ : StateSetting}

theorem reading_typed (laws : StateLaws σ) {st : State σ} (w : WF st) {q : PlaceAt} {name : String} {act : Act σ}
    (read : q.reading name = some act) (formed : act.formedIn st = true) :
    ∃ ty, valueTy (st.perform act) name = some ty := by
  unfold PlaceAt.reading at read
  split at read
  · cases read
    obtain ⟨_, ty, _, _, value⟩ := value_read laws w formed
    exact ⟨ty, value⟩
  · obtain ⟨ref, _, rfl⟩ := Option.map_eq_some_iff.1 read
    obtain ⟨ty, _, value⟩ := value_readThrough laws w formed
    exact ⟨ty, value⟩

/-- The acts of an atom leave its name a value with a type. -/
theorem atom_typed (laws : StateLaws σ) {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree}
    {acts : List (Act σ)} (h : atomActs rd name fuel a = some (acts, x)) {st : State σ} (w : WF st)
    (formed : st.actsFormed acts = true) : ∃ ty, valueTy (st.applyAll acts) x = some ty := by
  cases fuel with
  | zero =>
    unfold atomActs at h
    cases h
  | succ fuel =>
    unfold atomActs at h
    split at h
    · split at h
      · obtain ⟨ty, _, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        exact ⟨ty, value_lit (formed_one formed)⟩
      · cases h
    · split at h
      · obtain ⟨⟨as, _⟩, run, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        obtain ⟨ty, _, has⟩ := run_value laws run w formed
        exact ⟨ty, has.1⟩
      · obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.1 h
        refine ⟨ty, ?_⟩
        dsimp only at h
        split at h
        · obtain ⟨form, made, h⟩ := Option.bind_eq_some_iff.1 h
          cases made
          cases h
          obtain ⟨_, last, eq⟩ := last_formed laws w formed
          rw [eq]
          exact value_form last
        · obtain ⟨form, made, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨ref, _, rfl⟩ := Option.map_eq_some_iff.1 made
          cases h
          obtain ⟨_, last, eq⟩ := last_formed laws w formed
          rw [eq]
          exact value_refPart last
    · cases h
    · obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next root at_ _ =>
        split at h
        · cases h
          have shape : as ++ [Act.read name root [], .write root [] .consumed (name ++ " consumed")] =
              (as ++ [Act.read name root []]) ++ [.write root [] .consumed (name ++ " consumed")] := by simp
          rw [shape] at formed ⊢
          obtain ⟨w', last, eq⟩ := last_formed laws w formed
          obtain ⟨w0, read, eq'⟩ := last_formed laws w (formed_append formed).1
          obtain ⟨_, ty, _, _, value⟩ := value_read laws w0 read
          rw [← eq'] at value
          rw [eq]
          exact ⟨ty, (keeps_act laws w' last).value value⟩
        · cases h
      · cases h
    · split at h
      · obtain ⟨as, measured, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        exact ⟨_, measure_value laws measured w formed⟩
      · obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨act, read, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        obtain ⟨w', last, eq⟩ := last_formed laws w formed
        obtain ⟨ty, value⟩ := reading_typed laws w' read last
        exact ⟨ty, by rw [eq]; exact value⟩
    · cases h

end Value

/-! ## The row -/

section Rows

variable {prm : RowParams} {src : Source} {info : PosLookup} {pt : SourcePt} {act : ActId} {f : SourceFn}
  {pi : PosInfo}

/-- A row's end that makes an object evaluates the statement's expression that
makes one. -/
def Created (prm : RowParams) (src : Source) (s : Tree) : Control SourcePt → Prop
  | .create .. => ∃ e, RowCall s e ∧ Makes prm src e
  | _ => True

/-- The row's end makes no object. -/
def Uncreated : Control SourcePt → Prop
  | .create .. => False
  | _ => True

theorem updateRow_ends {Q : Control SourcePt → Prop} {scope : List (String × String)} {fuel : Nat} {u : UpdateCall}
    {resume : Option SourcePt} (call : ∀ q args dests r, Q (.call q args dests r)) :
    RowFinishes Q (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold updateRow takeUpdated
  apply RowFinishes.of_withPlace
  intro p
  dsimp only
  split
  · refine .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => ?_
    split
    · exact .finish _ (call _ _ _ _)
    · exact .outside _
  · refine .read _ _ fun _ => RowFinishes.of_withArgs fun _ => ?_
    split
    · exact .finish _ (call _ _ _ _)
    · exact .outside _

/-- Close `RowCall` from the facts the rows' dispatch leaves. -/
local macro "row_evaluates" : tactic => `(tactic| first
  | exact .value (by assumption) (by assumption) (by assumption)
  | exact .bound (by assumption) (by assumption) (by assumption) (by assumption)
  | exact .passed (by assumption) (by assumption) (by assumption) (by assumption)
  | exact .tested (.inl (by assumption)) (by assumption)
  | exact .tested (.inr (.inl (by assumption))) (by assumption)
  | exact .tested (.inr (.inr (.inl (by assumption)))) (by assumption)
  | exact .tested (.inr (.inr (.inr (by assumption)))) (by assumption)
  | exact .assigned (by assumption) (by assumption)
  | exact .given (by assumption) (by assumption)
  | exact .alone (by assumption) (by assumption)
  | exact .returned (by assumption) (by assumption))

set_option maxHeartbeats 8000000 in
/-- A row of a statement makes an object only by an expression it evaluates that
makes one. -/
theorem stmtRow_created :
    RowFinishes (Created prm src pi.stmt) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes (Created prm src pi.stmt)
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  simp only [stmtRow]
  refine RowFinishes.of_ite (fun _ => jump) (fun _ => ?_)
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact jump
    | with_reducible exact .finish _ True.intro
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact callRow_ends_at fun _ _ _ _ _ _ => True.intro)
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
         fun _ _ _ _ => True.intro)
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact RowFinishes.of_targetUpdateRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
         fun _ _ _ _ => True.intro)
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_startTargetRow fun _ _ _ _ _ => True.intro)
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => True.intro)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact updateRow_ends fun _ _ _ _ => True.intro)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact finishes_apply (fun _ _ _ => ⟨_, by row_evaluates, makes_of (by assumption)⟩) fun _ => True.intro)
    | exact .finish _ True.intro
    | dsimp only
    | split

set_option maxHeartbeats 8000000 in
/-- A statement makes no object at a phase after its first row. -/
theorem stmtRow_uncreated (later : laterAt pi.stmt.prod pt.phase = true) :
    RowFinishes Uncreated (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes Uncreated
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  simp only [stmtRow]
  refine RowFinishes.of_ite (fun _ => jump) (fun low => ?_)
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact jump
    | with_reducible exact .finish _ True.intro
    | exact (later_zero later (by assumption)).elim
    | exact (later_listed later (by assumption)).elim
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact callRow_ends_at fun _ _ _ _ _ _ => True.intro)
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
         fun _ _ _ _ => True.intro)
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_startTargetRow fun _ _ _ _ _ => True.intro)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exfalso
       clear jump
       have after : ¬ 20 ≤ pt.phase := low
       grind [laterAt])
    | exact .finish _ True.intro
    | dsimp only
    | split

/-- The row that ends a part's owner makes no object. -/
theorem holdRow_uncreated {m : PartMove} {second : Nat} :
    RowFinishes Uncreated (holdRow (fun q _ => q) prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ True.intro
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

/-- The row of a result list's stage makes an object only by the expression whose
value it makes. -/
def ListCreated (prm : RowParams) (src : Source) (scope : List (String × String)) (es : List Tree) (i : Nat)
    (second : Bool) : Control SourcePt → Prop
  | .create .. => ∃ e, listedExpr scope es i second = some e ∧ Makes prm src e
  | _ => True

theorem listRow_created {es : List Tree} {i : Nat} {second : Bool} :
    RowFinishes (ListCreated prm src pi.scope es i second) (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .outside _
  · rename_i e there
    have value : ∀ (scope : List (String × String)) (e' : Tree) (next : SourcePt),
        listedExpr pi.scope es i second = some e' → RowFinishes (ListCreated prm src pi.scope es i second)
          (match callOf prm src e' with
          | some (g, as) => callRow (fun q _ => q) prm src act scope pi.fuel g as [listSlot act i] (some next)
          | none =>
            match instanceOf? prm src pt.fn none e' with
            | some (t, as) => targetRow (fun q _ => q) prm src act scope pi.fuel t as (listSlot act i) (some next)
            | none =>
              match objectOf prm src e' with
              | some (op, [a]) => withAtom prm src act scope pi.fuel a fun h => op.apply h (listSlot act i) next
              | some _ => .outside "an object's creation or share with other than one argument"
              | none => withExpr prm src act scope pi.fuel e' fun h =>
                  .write (listSlot act i) h (.finish (.goto next))) := by
      intro scope e' next listed
      split
      · exact callRow_ends_at fun _ _ _ _ _ _ => True.intro
      · split
        · exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
            fun _ _ _ _ => True.intro
        · split
          · rename_i object
            exact RowFinishes.of_withAtom fun h =>
              finishes_apply (fun _ _ _ => ⟨e', listed, makes_of object⟩) fun _ => True.intro
          · exact .outside _
          · exact RowFinishes.of_withExpr fun h => .write _ _ _ (.finish _ True.intro)
    dsimp only
    split
    · rename_i whole
      exact value pi.scope e _ (by simp only [listedExpr, there, Option.bind_some, whole])
    · rename_i m whole
      split
      · rename_i second_
        exact value _ _ _ (by simp only [listedExpr, there, Option.bind_some, whole, second_, ↓reduceIte])
      · exact holdRow_uncreated.mono fun c h => by
          cases c <;> first | exact True.intro | exact h.elim

/-- Where the row at the point `p` of the statement `s0` evaluates `e`: the
statement's first row, or a stage of its result list. -/
def At (prm : RowParams) (src : Source) (f : SourceFn) (p : SourcePt) (s0 e : Tree) : Prop :=
  (listStage? prm src f.name s0.stmt p.phase = none ∧ ∃ s, Rowed f p s0 s ∧ RowCall s e) ∨
    ∃ es i second, listStage? prm src f.name s0.stmt p.phase = some (es, i, second) ∧
      listedExpr (scopeAt f p.pos) es i second = some e

/-- The row at a point with an edge makes an object only by an expression it
evaluates that makes one. -/
theorem sourceRow_created {p : SourcePt} {s0 : Tree} (caller : p.caller = none) (fn_ : src.fn? p.fn = some f)
    (named : p.fn = f.name) (stands : stmtAt f.body p.pos = some s0)
    (phase : listStage? prm src f.name s0.stmt p.phase = none → p.phase = 0 ∨ laterAt s0.stmt.prod p.phase = true ∨
      p.phase = afterPartMove ∧ (partMove? (scopeAt f p.pos) s0.stmt).isSome = true) :
    RowFinishes (fun c => match c with
      | .create .. => ∃ e, At prm src f p s0 e ∧ Makes prm src e
      | _ => True) (sourceRowOf prm src posInfo p act) := by
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt f p.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have quiet : ∀ c, Uncreated c → (match c with
      | .create .. => ∃ e, At prm src f p s0 e ∧ Makes prm src e
      | _ => True) := by
    intro c h
    cases c <;> first | exact True.intro | exact h.elim
  unfold sourceRowOf sourceRowWith
  simp only [caller, fn_, info]
  cases stage : listStage? prm src p.fn pi.stmt p.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    dsimp only
    refine listRow_created.mono fun c h => ?_
    cases c with
    | create kind walk v dest next =>
      obtain ⟨e, listed, makes⟩ := h
      rw [sc] at listed
      rw [st, named] at stage
      exact ⟨e, .inr ⟨es, i, second, stage, listed⟩, makes⟩
    | _ => exact True.intro
  | none =>
    dsimp only
    rw [st, named] at stage
    have phase := phase stage
    have made : ∀ s, Rowed f p s0 s → ∀ c, Created prm src s c → (match c with
        | .create .. => ∃ e, At prm src f p s0 e ∧ Makes prm src e
        | _ => True) := by
      intro s rowed c h
      cases c with
      | create kind walk v dest next =>
        obtain ⟨e, at_, makes⟩ := h
        exact ⟨e, .inl ⟨stage, s, rowed, at_⟩, makes⟩
      | _ => exact True.intro
    cases moved : partMove? pi.scope pi.stmt with
    | none =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      rcases phase with zero | later | ⟨_, moves⟩
      · exact stmtRow_created.mono (made _ (.inl ⟨zero, moved', st⟩))
      · exact (stmtRow_uncreated (by rw [st]; exact later)).mono quiet
      · rw [moved'] at moves
        cases moves
    | some m =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      refine RowFinishes.of_ite (fun _ => holdRow_uncreated.mono quiet) fun notZero => ?_
      rcases phase with zero | later | ⟨eleven, _⟩
      · exact absurd zero notZero
      · have other : p.phase ≠ afterPartMove := fun h => later_eleven (h ▸ later)
        refine (stmtRow_uncreated ?_).mono quiet
        show laterAt m.stmt.prod (if p.phase = afterPartMove then 0 else p.phase) = true
        rw [ite_eq_right other, Formed.partMove_prod moved']
        exact later
      · exact stmtRow_created.mono (made _ (.inr ⟨eleven, m, moved', rfl⟩))

end Rows

/-! ## The edges -/

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}

/-- The edge evaluates an object's argument, then gives the object a name, and
says which value the argument has. -/
structure Made (ed : SymEdge σ) : Prop where
  acts : ∃ acts v name ty rest rd fuel nm a, ed.object = some (acts, v) ∧ ed.acts = acts ++ Act.own name ty :: rest ∧
    atomActs rd nm fuel a = some (acts, v)
  call : ed.call = none
  exit : ed.exit = none

theorem made_edge {est : List String} {k : Nat} {q : Option Arrival} {acts after : List (Act σ)} {name v nm : String}
    {ty : σ.Ty} {owns : List (String × String)} {rd : ActReads σ} {fuel : Nat} {a : Tree}
    (value : atomActs rd nm fuel a = some (acts, v)) :
    ∀ ed ∈ (mkEdge f pt est k q (acts ++ [Act.own name ty] ++ after) none owns).map
      (fun x : SymEdge σ => { x with object := some (acts, v) }), Made ed := by
  intro ed mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  unfold mkEdge at hx
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 hx
  let leaves : List (Act σ) := (leavingRootsBy posInfo f pt.pos pt.phase pos phase est).map Act.leave
  refine ⟨⟨acts, v, name, ty, after ++ leaves, rd, fuel, nm, a, rfl, ?_, value⟩, rfl, rfl⟩
  show acts ++ [Act.own name ty] ++ after ++ leaves = acts ++ Act.own name ty :: (after ++ leaves)
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Close `RowCall` from the facts the edges' dispatch leaves. -/
local macro "edge_evaluates" : tactic => `(tactic| first
  | exact call_passed (by assumption) (by assumption)
  | exact call_bound (by assumption) (by first | assumption | with_unfolding_all assumption)
  | exact call_assigned (by assumption) (by first | assumption | with_unfolding_all assumption)
  | exact call_given (by assumption) (by first | assumption | with_unfolding_all assumption)
  | exact call_alone (by assumption) (by assumption)
  | exact call_returned (by assumption) (by assumption)
  | exact call_tested (by assumption) (by decide) (by first | assumption | with_unfolding_all assumption))

/-- The side of a `let` its row evaluates is no place. -/
theorem let_side {s e : Tree} (kind : s.prod = "let_stmt") (h : RowCall s e) :
    ∃ k ∈ s.kids, letParts.contains k.prod = true ∧ k.prod ≠ "place" := by
  cases h with
  | @tuple c _ _ call =>
    have is := found_prod call
    exact ⟨c, List.mem_of_find?_eq_some call, by rw [is]; decide, by rw [is]; decide⟩
  | @value v e _ form expr =>
    obtain ⟨mem, is⟩ := value_side form
    exact ⟨v, mem, by rcases is with is | is <;> rw [is] <;> decide, by rcases is with is | is <;> rw [is] <;> decide⟩
  | @bound rhs e _ _ right expr =>
    have is := found_prod right
    exact ⟨rhs, List.mem_of_find?_eq_some right, by rw [is]; decide, by rw [is]; decide⟩
  | @passed rhs e _ _ right expr =>
    have is := found_prod right
    exact ⟨rhs, List.mem_of_find?_eq_some right, by rw [is]; decide, by rw [is]; decide⟩
  | tested other => rcases other with other | other | other | other <;> simp [kind] at other
  | assigned other => simp [kind] at other
  | given other => simp [kind] at other
  | alone other => simp [kind] at other
  | returned other => simp [kind] at other

/-- A statement whose row evaluates an expression has one of these forms. -/
theorem call_kinds {s e : Tree} (h : RowCall s e) {k : String} (kind : (testKind? s).getD s.prod = k)
    (one : k ≠ "if_stmt") (two : k ≠ "match_stmt") :
    k ∈ ["let_stmt", "set_stmt", "give_stmt", "expr_stmt", "return_stmt"] := by
  obtain ⟨rfl, test⟩ := kind_of kind one two
  cases h with
  | tuple kind => simp [kind]
  | value kind => simp [kind]
  | bound kind => simp [kind]
  | passed kind => simp [kind]
  | assigned kind => simp [kind]
  | given kind => simp [kind]
  | alone kind => simp [kind]
  | returned kind => simp [kind]
  | tested kind =>
    exfalso
    have form := no_value test
    unfold testKind? at test
    rw [form] at test
    simp only [Option.getD_none] at test
    rcases kind with is | is | is | is
    · exact one is
    · exact two is
    · rw [is] at test
      cases test
    · rw [is] at test
      cases test

theorem call_exprs {s e : Tree} (h : RowCall s e) (kind : s.prod = "return_stmt") :
    ∃ x, s.kids.filter (·.prod == "expr") = [x] := by
  cases h with
  | returned _ exprs => exact ⟨_, exprs⟩
  | tested other => rcases other with other | other | other | other <;> simp [kind] at other
  | tuple other => simp [kind] at other
  | value other => simp [kind] at other
  | bound other => simp [kind] at other
  | passed other => simp [kind] at other
  | assigned other => simp [kind] at other
  | given other => simp [kind] at other
  | alone other => simp [kind] at other

set_option maxHeartbeats 16000000 in
/-- Where the first row of a statement evaluates an expression that makes an
object, each edge of the statement makes it. -/
theorem stmtEdges_made {s e : Tree} {rd : ActReads σ} {fuel : Nat} (zero : pt.phase = 0)
    (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1) (at_ : RowCall s e) (makes : Makes prm src e) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, Made ed := by
  have only : ∀ {e'}, RowCall s e' → Makes prm src e' := fun h => by
    rw [← rowCall_same one at_ h]
    exact makes
  have noCall : ∀ {e' dc}, declaredCall? prm sp src e' = some dc → RowCall s e' → False := fun found h => by
    rw [(only h).undeclared] at found
    cases found
  have noStart : ∀ {e' x}, spawnOf prm src e' = some x → RowCall s e' → False := fun found h => by
    rw [(only h).unspawned] at found
    cases found
  have noValue : ∀ {e' nm x}, exprActs prm sp src rd σ.truth fuel nm e' = some x → RowCall s e' → False :=
    fun found h => by
      rw [(only h).unread] at found
      cases found
  have noMatch : ∀ {e' nm x}, exprActs prm sp src rd σ.truth fuel nm (dispatchedExpr e') = some x →
      RowCall s e' → False :=
    fun found h => by
      rw [(only h).dispatched, (only h).unread] at found
      cases found
  have noTuple : (testKind? s).getD s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true → ∀ {dc},
      ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src (.node "expr" [c])) = some dc → False := by
    intro kind tuple dc found
    obtain ⟨c, call, declared⟩ := Option.bind_eq_some_iff.1 found
    exact noCall declared (call_tuple kind tuple call)
  have noPhase : ∀ {n}, pt.phase = n → n = 0 := fun h => h.symm.trans zero
  have kinds : ∀ {k}, (testKind? s).getD s.prod = k → k ≠ "if_stmt" → k ≠ "match_stmt" →
      k ∈ ["let_stmt", "set_stmt", "give_stmt", "expr_stmt", "return_stmt"] := fun h a b => call_kinds at_ h a b
  have single : (testKind? s).getD s.prod = "return_stmt" → (∀ e, s.kids.filter (·.prod == "expr") = [e] → False) →
      False := fun h none_ =>
    (call_exprs at_ (kind_of h (by decide) (by decide)).1).elim none_
  have whole : (testKind? s).getD s.prod = "let_stmt" → ∀ p, s.kids.find? (·.prod == "place") = some p → False := by
    intro kind p place
    have kind := (kind_of kind (by decide) (by decide)).1
    obtain ⟨k, mem, side, other⟩ := let_side kind at_
    have is := found_prod place
    have same := one_among (one kind) mem (List.mem_of_find?_eq_some place) side (by rw [is]; decide)
    exact other (same ▸ is)
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), Made ed := fun _ h => by cases h
  have hObject : ∀ q e name holder after, ∀ ed ∈ objectEdge q e name holder after, Made ed := by
    intro q e name holder after
    simp only [objectEdge]
    split
    · split
      · rename_i value _
        exact made_edge value
      · exact hNil
    · exact hNil
  have hApart : (testKind? s).getD s.prod = "let_stmt" → apart = none := by
    intro kind
    simp only [apart]
    split
    · rename_i place
      exact (whole kind _ place).elim
    · rfl
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding
  rw [ite_eq_right (show ¬ leavePhase 0 ≤ pt.phase from by rw [zero]; decide)]
  split
  all_goals
    with_reducible repeat' first
      | exact hNil
      | exact absurd (noPhase (by assumption)) (by decide)
      | exact absurd (kinds (by assumption) (by decide) (by decide)) (by decide)
      | exact hObject _ _ _ _ _
      | exact absurd (hApart (by assumption)) (Option.some_ne_none _)
      | exact (noCall (by assumption) (by edge_evaluates)).elim
      | exact (noStart (by assumption) (by edge_evaluates)).elim
      | exact (noValue (by assumption) (by edge_evaluates)).elim
      | exact (noMatch (by assumption) (by edge_evaluates)).elim
      | exact (noTuple (by assumption) (by assumption) (by assumption)).elim
      | exact (single (by assumption) (by assumption)).elim
      | split
      | (dsimp only)

theorem listEdges_made {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool} {e : Tree}
    (listed : listedExpr rd.names es i second = some e) (makes : Makes prm src e) :
    ∀ ed ∈ listEdges prm sp src f pt rd fuel es i second, Made ed := by
  unfold listEdges
  extract_lets nm value
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), Made ed := fun _ h => by cases h
  have hValue : ∀ rd leaves, ∀ ed ∈ value rd e leaves, Made ed := by
    intro rd leaves
    simp only [value]
    split
    · split
      · rename_i given _
        exact made_edge given
      · exact hNil
    · exact hNil
    · rename_i none_
      unfold Makes at makes
      rw [none_] at makes
      cases makes
  unfold listedExpr at listed
  obtain ⟨e0, there, listed⟩ := Option.bind_eq_some_iff.1 listed
  simp only [there]
  cases moved : partMove? rd.names (.node "return_stmt" [e0]) with
  | none =>
    simp only [moved, Option.some.injEq] at listed
    subst listed
    exact hValue _ _
  | some m =>
    simp only [moved] at listed
    split at listed
    · rename_i second_
      rw [Option.some.injEq] at listed
      simp only [second_, ↓reduceIte, listed]
      exact hValue _ _
    · cases listed

theorem stage_phase {caller : String} {s : Tree} {ph : Nat} {x : List Tree × Nat × Bool}
    (h : listStage? prm src caller s ph = some x) : ph = 0 ∨ 20 ≤ ph := by
  unfold listStage? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · exact .inl (by assumption)
      · split at h
        · exact .inr (by assumption)
        · cases h
    · cases h
  · cases h

/-- Where the row at a point evaluates an expression that makes an object, each
edge from the point makes it. -/
theorem symEdges_made {s0 e : Tree} (derived : Each RootTypes.Derived s0.stmt)
    (stands : stmtAt f.body pt.pos = some s0) (at_ : At prm src f pt s0 e) (makes : Makes prm src e) :
    ∀ ed ∈ symEdgesOf prm sp src f pt, Made ed := by
  unfold symEdgesOf
  simp only [stands]
  rcases at_ with ⟨stage, s, rowed, call⟩ | ⟨es, i, second, stage, listed⟩
  · have one := rowed_side derived rowed
    simp only [stage]
    rcases rowed with ⟨zero, moved, rfl⟩ | ⟨eleven, m, moved, rfl⟩
    · simp only [moved]
      exact stmtEdges_made zero one call makes
    · have later : (pt.phase == 0) = false := by rw [eleven]; rfl
      have second : (pt.phase == afterPartMove) = true := by rw [eleven]; rfl
      simp only [moved, later, second, Bool.false_eq_true, ↓reduceIte]
      intro ed mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
      obtain ⟨⟨acts, v, name, ty, rest, rd, fuel, nm, a, object, eq, value⟩, called, exit⟩ :=
        stmtEdges_made (pt := { pt with phase := 0 }) rfl one call makes x hx
      simp only [called]
      refine ⟨⟨acts, v, name, ty, rest ++ (m.names pt.pos).map fun (_, r) => .leave r, rd, fuel, nm, a, object, ?_,
        value⟩, rfl, exit⟩
      rw [eq]
      exact List.append_assoc acts (Act.own name ty :: rest) _
  · simp only [stage]
    exact listEdges_made listed makes

end Edges

/-! ## The code's list -/

section Source

open _root_.Kernel.DescribeProof.Formed (liveEdges partOf)

variable {R : Reader} {src : SourceProgram}

theorem part_objects (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    (partOf R src f).objects = (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
      fun e => e.object.map (SPt.of e.src, ·) := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have built : ∀ settled, (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).objects =
      (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
        fun e => e.object.map (SPt.of e.src, ·) := by
    intro settled
    unfold buildFn
    rw [entry]
    rfl
  unfold partOf settledFn
  dsimp only
  split
  · exact built _
  · split
    · exact built _
    · exact built _

theorem symbolic_objects (R : Reader) (src : SourceProgram) :
    (R.symbolic src).objects = (R.source src).fns.flatMap fun f => (partOf R src f).objects := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.objects) = _
  rw [List.flatMap_map]

variable {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
  {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- The code lists the object a row makes, with the acts that evaluate what it is
made with, a value with a type. -/
theorem created_listed (H : FormsProof.Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) {reach : StrandReach} {store : Store}
    {evs : List RowEvent} {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : SourcePt}
    (ran : execRow reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store evs (.create kind walk v dest next)) :
    ∃ acts x ty, (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects ∧
      (st0.applyAll acts).tyOf ((st0.applyAll acts).canon x) = some ty := by
  obtain ⟨g, hg, named, t0, stands, e, he, from_⟩ := Formed.point_edge accepts reads H.caller H.state
  obtain rfl : g = fn := Formed.same_of_nodup_map reads.functionKeys g hg fn H.mem (named.symm.trans H.named)
  have own := (Formed.edge_from he).1
  rw [from_] at own
  have ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) m.store [] =
      .ok store evs (.create kind walk v dest next) := by
    rcases H.row with row | row
    · rw [← row]
      exact ran
    · rw [row] at ran
      cases ran
  obtain ⟨x, at_, makes⟩ : ∃ x, At (R.params src) (R.source src) g f.point s0 x ∧ Makes (R.params src) (R.source src) x :=
    own_execRow_finishes reach (sourceRow_created H.caller H.fn_ H.named H.stands fun stage =>
      CallEdges.symEdges_later (sp := R.stateParams src) H.stands (List.ne_nil_of_mem own) stage) ran
  have made := symEdges_made (sp := R.stateParams src) (RootTypes.stmt_derived reads H.mem H.stands) H.stands at_ makes
    e own
  obtain ⟨acts, y, name, ty, rest, rd, fuel, nm, a, object, eq, value⟩ := made.acts
  have live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g := by
    refine he.resolve_right fun ending => ?_
    have ends := (List.mem_filter.1 ending).1
    rw [Formed.fnEdges_eq] at ends
    have ends := (List.mem_filter.1 ends).2
    rw [made.exit] at ends
    cases ends
  obtain ⟨taken, begins, transfer⟩ := (H.listed accepts reads).2.1 e own
  obtain ⟨after, taken_⟩ := begins.1 acts _ eq (Formed.atom_rootless value).plain
  have formed := H.formed _ transfer
  rw [taken_] at formed
  obtain ⟨ty', typed⟩ := atom_typed laws value (StateProof.Extend.wellFormed_iff.1 H.wellFormed)
    (RootTypes.formed_append formed).1
  refine ⟨acts, y, ty', ?_, typed⟩
  rw [symbolic_objects]
  refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
  rw [part_objects reads hg]
  exact List.mem_filterMap.2 ⟨e, live, by rw [object, from_]; rfl⟩

end Source

end Kernel.DescribeProof.ObjectRows
