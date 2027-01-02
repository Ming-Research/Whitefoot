module

public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# The rows and the edges that make an object (#2011)

A row makes an object where it evaluates a call of a prelude function that makes
one. Such a row is the evaluation of the call's one argument and then the
making of the object with its value (`stmtRow_single`, `listRow_whole`,
`listRow_second`), and each edge of that row evaluates the same argument and
names the object, a value of its own (`stmtEdges_made`, `listEdges_whole`,
`listEdges_second`) [SHARE-1]. `ObjectSites.lean` says which expression a point
evaluates.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code.
-/

@[expose] public section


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

theorem Makes.undeclared {caller : String} (h : Makes prm src e) : declaredCall? prm sp src caller e = none := by
  obtain ⟨ck, op, kids, tail, plain, callee⟩ := h.call
  have calls : callOf prm src e = none := by simp [callOf, kids, tail, plain, callee]
  unfold declaredCall?
  have inst : instanceOf? prm src caller none e = none := by
    simp [instanceOf?, kids, callee]
  rw [calls, inst]
  simp [kids, tail, plain, callee]

theorem Makes.untransferred {f : SourceFn} (h : Makes prm src e) : declaredTail? prm sp src f e = none := by
  obtain ⟨ck, op, kids, tail, _, _⟩ := h.call
  simp [declaredTail?, tailArgs, kids, tail]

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

theorem Makes.not_started {caller : String} (h : Makes prm src e) : startedCall? prm src caller e = none := by
  obtain ⟨ck, op, kids, _, _, callee⟩ := h.call
  unfold startedCall?
  rw [h.unspawned]
  have inst : instanceOf? prm src caller (some "spawn") e = none := by
    simp [instanceOf?, kids, callee]
  simp [inst]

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
      split at h
      · obtain ⟨⟨as, p⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨bs, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, selected, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        obtain ⟨ty, _, value⟩ := selecting_value laws selected w formed
        exact ⟨ty, value⟩
      · obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.1 h
        refine ⟨ty, ?_⟩
        dsimp only at h
        split at h
        · obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          have pair (a b : Act σ) : as ++ [a,b] = as ++ [a] ++ [b] := by simp
          unfold descriptorActs at formed ⊢
          rw [pair] at formed ⊢
          obtain ⟨_,last,eq⟩ := last_formed laws w formed
          rw [eq]
          exact value_formRange last
        ·
          unfold PlaceAt.forming at h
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

/-- The row's end makes no object. -/
def Uncreated : Control SourcePt → Prop
  | .create .. => False
  | _ => True

/-- The row makes no object, or it evaluates the one argument of an expression
of which `P` holds and does the object operation with its value. -/
def Single (prm : RowParams) (src : Source) (P : Tree → Prop) (act : ActId) (scope : List (String × String))
    (fuel : Nat) (row : Row SourcePt) : Prop :=
  RowFinishes Uncreated row ∨ ∃ e op a d n, P e ∧ objectOf prm src e = some (op, [a]) ∧
    row = withAtom prm src act scope fuel a fun h => op.apply h d n

section Single

variable {P : Tree → Prop} {scope : List (String × String)} {fuel : Nat} {row : Row SourcePt}

theorem Single.quiet (h : RowFinishes Uncreated row) : Single prm src P act scope fuel row := .inl h

theorem Single.makes {e a : Tree} {op : ObjectOp} {as : List Tree} {d : Place} {n : SourcePt}
    (object : objectOf prm src e = some (op, as)) (one : as = [a]) (at_ : P e) :
    Single prm src P act scope fuel (withAtom prm src act scope fuel a fun h => op.apply h d n) := by
  subst one
  exact .inr ⟨e, op, a, d, n, at_, object, rfl⟩

theorem Single.of_ite {c : Prop} [Decidable c] {x y : Row SourcePt} (one : c → Single prm src P act scope fuel x)
    (two : ¬ c → Single prm src P act scope fuel y) : Single prm src P act scope fuel (if c then x else y) := by
  by_cases h : c
  · rw [ite_eq_left h]
    exact one h
  · rw [ite_eq_right h]
    exact two h

theorem Single.mono {P' : Tree → Prop} (h : Single prm src P act scope fuel row) (f : ∀ e, P e → P' e) :
    Single prm src P' act scope fuel row :=
  h.imp id fun ⟨e, op, a, d, n, at_, rest⟩ => ⟨e, op, a, d, n, f e at_, rest⟩

end Single

theorem edge_uncreated {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
    {target : Option Arrival} :
    RowFinishes Uncreated (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
  RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro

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

/-- One step of a row that makes no object. -/
local macro "row_quiet" : tactic => `(tactic| first
  | with_reducible exact .outside _
  | with_reducible exact edge_uncreated
  | with_reducible exact .finish _ True.intro
  | with_reducible apply RowFinishes.write
  | with_reducible apply RowFinishes.of_writeAll
  | (with_reducible apply RowFinishes.consume; intro)
  | (with_reducible apply RowFinishes.read; intro)
  | (with_reducible apply RowFinishes.of_withArgs; intro)
  | (with_reducible apply RowFinishes.of_withPlace; intro)
  | (with_reducible apply RowFinishes.of_withHandles; intro)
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
  | exact .finish _ True.intro)

set_option maxHeartbeats 8000000 in
/-- A row of a statement makes an object only with the argument of an expression
it evaluates that makes one. -/
theorem stmtRow_single :
    Single prm src (RowCall pi.stmt) act pi.scope pi.fuel (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn]
  refine Single.of_ite (fun _ => .quiet edge_uncreated) (fun _ => ?_)
  repeat' first
    | (with_reducible show Single _ _ _ _ _ _ (withAtom _ _ _ _ _ _ fun h => ObjectOp.apply _ h _ _)
       exact Single.makes (by assumption) (by first | rfl | assumption) (by row_evaluates))
    | row_quiet
    | (with_reducible refine Single.quiet ?_
       row_quiet)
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
  simp only [stmtRow, routeReturn]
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
    | (with_reducible apply RowFinishes.of_withHandles; intro)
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

section Listed

variable {es : List Tree} {i : Nat} {second : Bool} {e : Tree} (there : es[i]? = some e)
include there

/-- The row of a result list's stage makes an object only with the argument of
the expression whose value it makes. -/
theorem listRow_whole (whole : partMove? pi.scope (.node "return_stmt" [e]) = none) :
    Single prm src (· = e) act pi.scope pi.fuel (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  simp only [there, listedItem, whole]
  split
  · exact .quiet (callRow_ends_at fun _ _ _ _ _ _ => True.intro)
  · split
    · exact .quiet (RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
        fun _ _ _ _ => True.intro)
    · split
      · next object => exact .makes object rfl rfl
      · exact .quiet (.outside _)
      · exact .quiet (RowFinishes.of_withExpr fun h => .write _ _ _ (.finish _ True.intro))

/-- So does the second row of a stage whose expression moves a part. -/
theorem listRow_second {m : PartMove} (moved : partMove? pi.scope (.node "return_stmt" [e]) = some m) :
    Single prm src (· = (rowExprs m.stmt).headD e) act ((listedItem pi.scope i e).names pt.pos m ++ pi.scope) pi.fuel
      (listRow (fun q _ => q) prm src pt act pi es i true) := by
  unfold listRow
  simp only [there, listedItem, moved, ListedItem.evaluated, ↓reduceIte]
  split
  · exact .quiet (callRow_ends_at fun _ _ _ _ _ _ => True.intro)
  · split
    · exact .quiet (RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
        fun _ _ _ _ => True.intro)
    · split
      · next object => exact .makes object rfl rfl
      · exact .quiet (.outside _)
      · exact .quiet (RowFinishes.of_withExpr fun h => .write _ _ _ (.finish _ True.intro))

/-- The first of its two rows makes none. -/
theorem listRow_first {m : PartMove} (moved : partMove? pi.scope (.node "return_stmt" [e]) = some m) :
    RowFinishes Uncreated (listRow (fun q _ => q) prm src pt act pi es i false) := by
  unfold listRow
  simp only [there, listedItem, moved, Bool.false_eq_true, ↓reduceIte]
  exact holdRow_uncreated

end Listed

end Rows

/-! ## The edges -/

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}

/-- The edge evaluates an object's argument, the atom `a`, then gives the object
a name, and says which value the argument has. -/
structure Made (rd : ActReads σ) (fuel : Nat) (a : Tree) (ed : SymEdge σ) : Prop where
  acts : ∃ acts v name ty rest nm, ed.object = some (acts, v) ∧ ed.acts = acts ++ Act.own name ty :: rest ∧
    atomActs rd nm fuel a = some (acts, v)
  call : ed.call = none
  exit : ed.exit = none

theorem made_edge {est : List String} {k : Nat} {q : Option Arrival} {acts after : List (Act σ)} {name v nm : String}
    {ty : σ.Ty} {owns : List (String × String)} {rd : ActReads σ} {fuel : Nat} {a : Tree}
    (value : atomActs rd nm fuel a = some (acts, v)) :
    ∀ ed ∈ (mkEdge f pt est k q (acts ++ [Act.own name ty] ++ after) none owns).map
      (fun x : SymEdge σ => { x with object := some (acts, v) }), Made rd fuel a ed := by
  intro ed mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  unfold mkEdge at hx
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 hx
  let leaves : List (Act σ) := (leavingRootsBy posInfo f pt.pos pt.phase pos phase est).map Act.leave
  refine ⟨⟨acts, v, name, ty, after ++ leaves, nm, rfl, ?_, value⟩, rfl, rfl⟩
  show acts ++ [Act.own name ty] ++ after ++ leaves = acts ++ Act.own name ty :: (after ++ leaves)
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- So it is where nothing follows the object's own act. -/
theorem made_last {est : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)} {name v nm : String}
    {ty : σ.Ty} {owns : List (String × String)} {rd : ActReads σ} {fuel : Nat} {a : Tree}
    (value : atomActs rd nm fuel a = some (acts, v)) :
    ∀ ed ∈ (mkEdge f pt est k q (acts ++ [Act.own name ty]) none owns).map
      (fun x : SymEdge σ => { x with object := some (acts, v) }), Made rd fuel a ed := by
  have all := made_edge (f := f) (pt := pt) (est := est) (k := k) (q := q) (after := []) (name := name) (ty := ty)
    (owns := owns) value
  rwa [List.append_nil] at all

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
object, each edge of the statement makes it with the same argument. -/
theorem stmtEdges_made {s e a : Tree} {op : ObjectOp} {rd : ActReads σ} {fuel : Nat} (zero : pt.phase = 0)
    (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1) (at_ : RowCall s e)
    (object : objectOf prm src e = some (op, [a])) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, Made rd fuel a ed := by
  have makes : Makes prm src e := makes_of object
  have only : ∀ {e'}, RowCall s e' → Makes prm src e' := fun h => by
    rw [← rowCall_same one at_ h]
    exact makes
  have noCall : ∀ {e' dc}, declaredCall? prm sp src f.name e' = some dc → RowCall s e' → False := fun found h => by
    rw [(only h).undeclared] at found
    cases found
  have noTail : ∀ {e' dc}, declaredTail? prm sp src f e' = some dc → RowCall s e' → False := fun found h => by
    rw [(only h).untransferred] at found
    cases found
  have noStart : ∀ {e' x}, startedCall? prm src f.name e' = some x → RowCall s e' → False := fun found h => by
    rw [(only h).not_started] at found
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
      ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src f.name (.node "expr" [c])) = some dc → False := by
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
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), Made rd fuel a ed := fun _ h => by cases h
  have hObject : ∀ q e' name holder after, RowCall s e' → ∀ ed ∈ objectEdge q e' name holder after,
      Made rd fuel a ed := by
    intro q e' name holder after call
    have same : objectOf prm src e' = some (op, [a]) := by
      rw [← rowCall_same one at_ call]
      exact object
    simp only [objectEdge, same]
    split
    · next value _ => exact made_edge value
    · exact hNil
  have hApart : (testKind? s).getD s.prod = "let_stmt" → apart = none := by
    intro kind
    simp only [apart]
    split
    · rename_i place
      exact (whole kind _ place).elim
    · rfl
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  rw [ite_eq_right (show ¬ leavePhase 0 ≤ pt.phase from by rw [zero]; decide)]
  split
  all_goals
    with_reducible repeat' first
      | exact hNil
      | exact absurd (noPhase (by assumption)) (by decide)
      | exact absurd (kinds (by assumption) (by decide) (by decide)) (by decide)
      | exact hObject _ _ _ _ _ (by edge_evaluates)
      | exact absurd (hApart (by assumption)) (Option.some_ne_none _)
      | exact (noCall (by assumption) (by edge_evaluates)).elim
      | exact (noTail (by assumption) (by edge_evaluates)).elim
      | exact (noStart (by assumption) (by edge_evaluates)).elim
      | exact (noValue (by assumption) (by edge_evaluates)).elim
      | exact (noMatch (by assumption) (by edge_evaluates)).elim
      | exact (noTuple (by assumption) (by assumption) (by assumption)).elim
      | exact (single (by assumption) (by assumption)).elim
      | split
      | (dsimp only)

section Listed

variable {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool} {e a : Tree} {op : ObjectOp}
  (there : es[i]? = some e)
include there

/-- So does each edge of a result list's stage. -/
theorem listEdges_whole (whole : partMove? rd.names (.node "return_stmt" [e]) = none)
    (object : objectOf prm src e = some (op, [a])) :
    ∀ ed ∈ listEdges prm sp src f pt rd fuel es i second, Made rd fuel a ed := by
  unfold listEdges
  simp only [there, listedItem, whole, (makes_of object).undeclared, object]
  split
  · next value _ => exact made_last value
  · intro _ h
    cases h

/-- And each edge of the second row of a stage whose expression moves a part. -/
theorem listEdges_second {m : PartMove} (moved : partMove? rd.names (.node "return_stmt" [e]) = some m)
    (object : objectOf prm src ((rowExprs m.stmt).headD e) = some (op, [a])) :
    ∀ ed ∈ listEdges prm sp src f pt rd fuel es i true,
      Made { rd with names := (listedItem rd.names i e).names pt.pos m ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) } fuel a ed := by
  unfold listEdges
  simp only [there, listedItem, moved, ListedItem.evaluated, (makes_of object).undeclared, object, ↓reduceIte]
  split
  · next value _ => exact made_last value
  · intro _ h
    cases h

end Listed

end Edges

end Kernel.DescribeProof.ObjectRows
