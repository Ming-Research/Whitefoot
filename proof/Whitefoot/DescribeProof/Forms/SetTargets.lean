module

public import Whitefoot.DescribeProof.Forms.Returning.ListTargets
public import Whitefoot.DescribeProof.RootTypes.RowStatement

/-!
# The rows that go on at phase 1 of an assignment (#2122)

An assignment that takes its value through phase 1 reads it out of a hidden
slot. No row of another statement goes on there (`sourceRow_near`), and where
the right side makes an object or a further handle, its own row does so only by
the control that writes the handle to the slot (`sourceRow_makes`). This speaks
of the machine's rows, as `SlotOrigin.set_back` does of the edges.
-/

@[expose] public section


namespace Kernel.FormsProof.SetSlot

open DescribeProof DescribeProof.Formed ListStage
open AtomicInside (of_startTargetRow of_holdRow)

/-- The point is of the function that `p` is of, and at phase 1 of an
assignment only where that is the statement of `p`. -/
def Near (f : SourceFn) (p n : SourcePt) : Prop :=
  n.fn = p.fn ∧ (n.phase = 1 → prodAt f.body n.pos = some "set_stmt" → n.pos = p.pos)

/-- The control writes a handle to the binding `dest` and goes on at `n`. -/
def WritesHandle (dest : Place) (n : SourcePt) (ctl : Control SourcePt) : Prop :=
  (∃ k walk v, ctl = .create k walk v dest n) ∨ ∃ o, ctl = .share o dest n

/-- A control that goes on at phase 1 of the statement of `p` writes a handle to
`dest`. -/
def Makes (p : SourcePt) (dest : Place) (ctl : Control SourcePt) : Prop :=
  ∀ n ∈ ctl.continuations, n.phase = 1 → n.pos = p.pos → WritesHandle dest n ctl

section Rows

variable {prm : RowParams} {src : Source} {info : PosLookup} {act : ActId} {scope : List (String × String)}
  {fuel : Nat} {p n : SourcePt} {f : SourceFn} {t : Tree} {pi : PosInfo}

private theorem near_here {ph : Nat} {c : Option SiteCaller} : Near f p ⟨p.fn, p.pos, ph, c⟩ := ⟨rfl, fun _ _ => rfl⟩

private theorem near_lit {pos : SPos} {ph : Nat} {c : Option SiteCaller} (h : ph ≠ 1) : Near f p ⟨p.fn, pos, ph, c⟩ :=
  ⟨rfl, fun bad _ => absurd bad h⟩

private theorem near_walk {k : Nat} {here : Bool} {b : SPos} {i : Nat} {a : Arrival}
    (h : resumeCore f.body k here b i = some a) : Near f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } :=
  ⟨rfl, fun one kind => by
    rw [(RootTypes.resume_between _ _ _ _ _ _ h).2 one] at kind
    exact absurd kind (by decide)⟩

/-- Every point the control goes on at is one of `G`. -/
abbrev All (G : SourcePt → Prop) (ctl : Control SourcePt) : Prop := ∀ n ∈ ctl.continuations, G n

variable {G : SourcePt → Prop}

private theorem all_one {ctl : Control SourcePt} (on : ctl.continuations = [n]) (h : G n) : All G ctl := by
  intro n' mem
  rw [on, List.mem_singleton] at mem
  exact mem ▸ h

private theorem all_none {ctl : Control SourcePt} (on : ctl.continuations = []) : All G ctl :=
  fun _ mem => absurd (on ▸ mem) List.not_mem_nil

private theorem map_all {A : Type} {q : A → SourcePt} {o : Option A} {r : SourcePt} (h : o.map q = some r)
    (hq : ∀ a, o = some a → G (q a)) : G r := by
  obtain ⟨a, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact hq a eq

private theorem some_all {q r : SourcePt} (h : some q = some r) (hq : G q) : G r := by
  cases h
  exact hq

private theorem of_targetRow {t : CallTarget} {as : List Tree} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → G r) :
    RowFinishes (All G) (targetRow (fun q _ => q) prm src act scope fuel t as dest resume) :=
  RowFinishes.of_withAtoms fun _ => of_enterTarget fun r eq _ on _ _ mem => on _ mem ▸ hr r eq

private theorem of_targetUpdateRow {u : TargetUpdate} {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → G r) :
    RowFinishes (All G) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  have ends : ∀ {hs dest}, RowFinishes (All G) (enterTarget (fun q _ => q) u.target hs dest resume) :=
    of_enterTarget fun r eq _ on _ _ mem => on _ mem ▸ hr r eq
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => RowFinishes.of_withAtoms fun _ => ends
  · exact .read _ _ fun _ => RowFinishes.of_withAtoms fun _ => ends

/-- An edge goes on where it leads, or at the completion of the atomic
statement it leaves. -/
private theorem of_edge {est own : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {pos : SPos} {ph : Nat}
    (h : ∀ a, target = some a → G { fn := f.name, pos := a.1.1, phase := a.1.2 })
    (completes : G ⟨f.name, pos, 12, none⟩) :
    RowFinishes (All G) (edge (fun q _ => q) prm info f act pos ph est target first own) := by
  unfold edge
  cases target with
  | none => exact .outside _
  | some a =>
    have here : G ⟨f.name, (throughCompletion f.body pos ph a).1.1, (throughCompletion f.body pos ph a).1.2, none⟩ := by
      unfold throughCompletion
      split
      · exact completes
      · exact h a rfl
    simp only [Option.map_some]
    generalize throughCompletion f.body pos ph a = b at here
    obtain ⟨⟨q, r⟩, ps⟩ := b
    dsimp only at here ⊢
    split
    · exact .finish _ (all_one rfl here)
    · exact .finish _ (all_one rfl here)

set_option maxHeartbeats 8000000 in
/-- The row of a statement goes on at phase 1 of no other assignment. -/
theorem stmtRow_near (fn : src.fn? p.fn = some f) (next_ : pi.next = followingWith f.body p.pos) :
    RowFinishes (All (Near f p)) (stmtRow (fun q _ => q) prm src info p act f pi) := by
  have name : f.name = p.fn := by simpa using List.find?_some fn
  have after : ∀ {a}, pi.next = some a → Near f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } := by
    intro a h
    rw [next_] at h
    exact near_walk h
  have continues : ∀ {a : Arrival}, Near f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } →
      Near f p ⟨p.fn, (stmtContinuation info f p.pos a).1.1, (stmtContinuation info f p.pos a).1.2, none⟩ := by
    intro a h
    unfold stmtContinuation
    split
    · exact h
    · exact near_here
  have resumed : ∀ a, pi.next = some a → Near f p
      ⟨p.fn, (stmtContinuation info f p.pos a).1.1, (stmtContinuation info f p.pos a).1.2, none⟩ :=
    fun a h => continues (after h)
  have edge_ : ∀ {est own first target},
      (∀ a, target = some a → Near f p { fn := p.fn, pos := a.1.1, phase := a.1.2 }) →
      RowFinishes (All (Near f p)) (edge (fun q _ => q) prm info f act p.pos p.phase est target first own) :=
    fun h => of_edge (fun a eq => by rw [name]; exact h a eq) (by rw [name]; exact near_here)
  have jumpNext : ∀ {est own first}, RowFinishes (All (Near f p))
      (edge (fun q _ => q) prm info f act p.pos p.phase est pi.next first own) := edge_ fun _ h => after h
  have jumpResumed : ∀ {est own first}, RowFinishes (All (Near f p))
      (edge (fun q _ => q) prm info f act p.pos p.phase est (pi.next.map (stmtContinuation info f p.pos)) first own) :=
    edge_ fun a h => by
      obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 h
      exact continues (after found)
  have tests : ∀ {k a}, testEdge f.body p.pos pi.stmt pi.next k = some a →
      Near f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } := by
    intro k a h
    unfold testEdge at h
    split at h
    · exact near_walk h
    · exact after h
  have jumpTest : ∀ {est own first k}, RowFinishes (All (Near f p))
      (edge (fun q _ => q) prm info f act p.pos p.phase est (testEdge f.body p.pos pi.stmt pi.next k) first own) :=
    edge_ fun _ h => tests h
  have jumpEnter : ∀ {est own first q k}, RowFinishes (All (Near f p))
      (edge (fun q _ => q) prm info f act p.pos p.phase est (enterWith f.body q k) first own) :=
    edge_ fun _ h => near_walk h
  have jumpAfter : ∀ {est own first q}, RowFinishes (All (Near f p))
      (edge (fun q _ => q) prm info f act p.pos p.phase est (followingWith f.body q) first own) :=
    edge_ fun _ h => near_walk h
  have jumpJoined : ∀ {est own first b ss key}, RowFinishes (All (Near f p))
      (edge (fun q _ => q) prm info f act p.pos p.phase est (joinTarget f.body b ss key) first own) :=
    edge_ fun _ h => near_walk h
  have jumpHere : ∀ {est own first ph}, RowFinishes (All (Near f p))
      (edge (fun q _ => q) prm info f act p.pos p.phase est (some ((p.pos, ph), [])) first own) :=
    edge_ fun a h => by cases h; exact near_here
  have jumpLoop : ∀ {est own first q}, RowFinishes (All (Near f p))
      (edge (fun q _ => q) prm info f act p.pos p.phase est (some ((q, 3), [])) first own) :=
    edge_ fun a h => by cases h; exact near_lit (ph := 3) (by decide)
  have chosen : ∀ {est k q}, testTarget info f p.pos p.phase est pi.stmt k
      (testEdge f.body p.pos pi.stmt pi.next k) = some q → Near f p { fn := p.fn, pos := q.1.1, phase := q.1.2 } := by
    intro est k q h
    unfold testTarget at h
    obtain ⟨a, found, eq⟩ := Option.map_eq_some_iff.1 h
    dsimp only at eq
    split at eq
    · rw [← eq]
      unfold throughCompletion
      split
      · exact near_here
      · exact tests found
    · rw [← eq]
      exact near_here
  have begins : ∀ {o hd entry}, enterWith f.body p.pos 0 = some entry → All (Near f p)
      (.atomicBegin o hd { fn := p.fn, pos := entry.1.1, phase := entry.1.2 }) :=
    fun h => all_one rfl (near_walk h)
  have tested : ∀ {entry}, enterWith f.body p.pos 0 = some entry → All (Near f p)
      (.goto { fn := p.fn, pos := entry.1.1, phase := entry.1.2 }) := fun h => all_one rfl (near_walk h)
  clear edge_ tests
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun _ => jumpTest) (fun _ => ?_)
  -- Each goal is a row, whose head says which of the facts above can close it.
  repeat' first
    | with_reducible exact .outside _
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible refine RowFinishes.of_withHandles ?_; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (edge _ _ _ _ _ _ _ _ _ _ _)
       first
         | exact jumpNext
         | exact jumpResumed
         | exact jumpEnter
         | exact jumpAfter
         | exact jumpJoined
         | exact jumpHere
         | exact jumpLoop)
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       refine of_callRow fun _ _ _ eq => all_one rfl ?_
       first
         | exact some_all eq near_here
         | exact map_all eq resumed
         | exact map_all eq fun _ _ => near_here
         | exact map_all eq fun _ h => continues (near_walk h))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       refine of_targetRow fun _ eq => ?_
       first
         | exact some_all eq near_here
         | exact map_all eq resumed
         | exact map_all eq fun _ h => continues (near_walk h))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact of_targetUpdateRow fun _ eq => map_all eq resumed)
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       refine of_startTargetRow fun _ _ _ _ _ eq => all_one rfl ?_
       first
         | exact map_all eq resumed
         | exact map_all eq fun _ h => after h)
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => all_none rfl)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact of_updateRow fun _ _ _ _ eq => all_one rfl (map_all eq resumed))
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       refine of_apply fun _ on _ => all_one on ?_
       first
         | exact near_here
         | exact some_all (by assumption) near_here
         | exact map_all (by assumption) resumed
         | exact map_all (by assumption) fun _ h => continues (near_walk h))
    | (with_reducible refine .finish _ ?_
       first
         | exact begins (by assumption)
         | exact tested (by assumption)
         | exact all_none rfl
         | exact all_one rfl near_here
         | exact all_one rfl (near_lit (by decide))
         | exact all_one rfl (chosen (by assumption))
         | exact all_one rfl (map_all (by assumption) resumed)
         | exact all_one rfl (map_all (by assumption) fun _ h => after h))
    | dsimp only
    | split

/-- A stage of a returned list goes on at a stage of the same return. -/
private theorem listRow_near {es : List Tree} {i : Nat} {second : Bool} :
    RowFinishes (All (Near f p)) (listRow (fun q _ => q) prm src p act pi es i second) := by
  unfold listRow
  repeat' first
    | with_reducible exact .outside _
    | with_reducible apply RowFinishes.write
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact of_callRow fun _ _ _ eq => all_one rfl (some_all eq near_here))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       exact of_targetRow fun _ eq => some_all eq near_here)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact of_apply fun _ on _ => all_one on near_here)
    | (with_reducible show RowFinishes _ (holdRow _ _ _ _ _ _ _ _)
       exact of_holdRow fun _ => all_one rfl near_here)
    | (with_reducible refine .finish _ ?_
       exact all_one rfl near_here)
    | dsimp only
    | split

/-- The row at a point of a source goes on at phase 1 of no assignment but its
own. -/
theorem sourceRow_near (fn : src.fn? p.fn = some f) (plain : p.caller = none) :
    RowFinishes (All (Near f p)) (sourceRowWith (fun q _ => q) prm src posInfo p act) := by
  cases at' : stmtAt f.body p.pos with
  | none =>
    have hi : posInfo f p.pos = none := by simp [posInfo, at']
    simp only [sourceRowWith, plain, fn, hi]
    exact .outside _
  | some t =>
    obtain ⟨pi, hi, _, _, _, next_⟩ := position_info at'
    cases stage : listStage? prm src p.fn pi.stmt p.phase with
    | some found =>
      obtain ⟨es, i, second⟩ := found
      simp only [sourceRowWith, plain, fn, hi, stage]
      exact listRow_near
    | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, fn, hi, stage, moves]
        exact stmtRow_near fn next_
      | some m =>
        by_cases zero : p.phase = 0
        · simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_left zero]
          exact of_holdRow fun _ => all_one rfl near_here
        · have row : RowFinishes (All (Near f p)) _ := stmtRow_near (prm := prm) (info := posInfo) (act := act)
            (p := { p with phase := if p.phase = afterPartMove then 0 else p.phase })
            (pi := { pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope }) fn next_
          simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_right zero]
          simpa only [plain] using row

/-! ## The assignment's own rows -/

/-- The point is no phase 1 of the statement of `p`. -/
def Off (p n : SourcePt) : Prop := n.phase = 1 → n.pos ≠ p.pos

private theorem off_lit {name : String} {pos : SPos} {ph : Nat} {c : Option SiteCaller} (h : ph ≠ 1) :
    Off p ⟨name, pos, ph, c⟩ := fun bad => absurd bad h

private theorem off_walk (kind : prodAt f.body p.pos = some "set_stmt") {k : Nat} {here : Bool} {b : SPos} {i : Nat}
    {a : Arrival} {name : String} (h : resumeCore f.body k here b i = some a) :
    Off p { fn := name, pos := a.1.1, phase := a.1.2 } := fun one eq => by
  have loop := (RootTypes.resume_between _ _ _ _ _ _ h).2 one
  rw [show a.1.1 = p.pos from eq, kind] at loop
  exact absurd loop (by decide)

private theorem makes_off {dest : Place} {ctl : Control SourcePt} (h : All (Off p) ctl) : Makes p dest ctl :=
  fun n mem one eq => absurd eq (h n mem one)

private theorem of_make {op : ObjectOp} {h : Held} {dest : Place} :
    RowFinishes (Makes p dest) (op.apply h dest n) := by
  have created : ∀ {k walk v}, Makes p dest (.create k walk v dest n) := by
    intro k walk v n' mem _ _
    obtain rfl : n' = n := List.mem_singleton.1 mem
    exact Or.inl ⟨k, walk, v, rfl⟩
  have shared : ∀ {o}, Makes p dest (.share o dest n) := by
    intro o n' mem _ _
    obtain rfl : n' = n := List.mem_singleton.1 mem
    exact Or.inr ⟨o, rfl⟩
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _
    | exact .finish _ created
    | exact .finish _ shared
    | (apply RowFinishes.read; intro)
    | split

set_option maxHeartbeats 8000000 in
/-- An assignment whose right side makes an object or a handle goes on at its
phase 1 by the control that writes the handle to its slot. -/
theorem stmtRow_makes {e : Tree} {op : ObjectOp} {as : List Tree} (kind : pi.stmt.prod = "set_stmt")
    (here : prodAt f.body p.pos = some "set_stmt") (next_ : pi.next = followingWith f.body p.pos)
    (update : updateOf prm src pi.stmt = none) (updated : targetUpdateOf? prm src p.fn pi.stmt = none)
    (right : pi.stmt.kids.find? (·.prod == "expr") = some e) (call : callOf prm src e = none)
    (object : objectOf prm src e = some (op, as)) :
    RowFinishes (Makes p (Place.binding act (hiddenName "result" p.pos)))
      (stmtRow (fun q _ => q) prm src info p act f pi) := by
  have only : ∀ k, pi.stmt.prod = k → k ≠ "set_stmt" → False := fun k is ne => ne (is.symm.trans kind)
  have jump : ∀ {est own first target}, (∀ a, target = some a → Off p { fn := f.name, pos := a.1.1, phase := a.1.2 }) →
      RowFinishes (Makes p (Place.binding act (hiddenName "result" p.pos)))
        (edge (fun q _ => q) prm info f act p.pos p.phase est target first own) := fun h =>
    (of_edge h (off_lit (by decide))).mono fun _ => makes_off
  have after : ∀ a, pi.next = some a → Off p { fn := f.name, pos := a.1.1, phase := a.1.2 } := by
    intro a h
    rw [next_] at h
    exact off_walk here h
  have tests : ∀ k a, testEdge f.body p.pos pi.stmt pi.next k = some a →
      Off p { fn := f.name, pos := a.1.1, phase := a.1.2 } := by
    intro k a h
    unfold testEdge at h
    split at h
    · exact off_walk here h
    · exact after a h
  clear kind
  simp only [stmtRow, update, updated, right, call, object]
  refine RowFinishes.of_ite (fun _ => jump (tests _)) (fun _ => ?_)
  repeat' first
    | (exfalso
       exact only _ (by assumption) (by decide))
    | with_reducible exact .outside _
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible show RowFinishes _ (edge _ _ _ _ _ _ _ _ _ _ _)
       first
         | exact jump after
         | exact jump fun _ h => off_walk here h)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact of_make)
    | (with_reducible refine .finish _ (makes_off ?_)
       first
         | exact all_none rfl
         | exact all_one rfl (off_lit (by decide)))
    | dsimp only
    | split

/-- The row at a point of an assignment whose right side, as the row evaluates
it, makes an object or a handle. -/
theorem sourceRow_makes {e : Tree} {op : ObjectOp} {as : List Tree} (fn : src.fn? p.fn = some f)
    (plain : p.caller = none) (at' : stmtAt f.body p.pos = some t) (kind : t.stmt.prod = "set_stmt")
    (update : updateOf prm src (RootTypes.rowStmt f p.pos t) = none)
    (updated : targetUpdateOf? prm src p.fn (RootTypes.rowStmt f p.pos t) = none)
    (right : (RootTypes.rowStmt f p.pos t).kids.find? (·.prod == "expr") = some e) (call : callOf prm src e = none)
    (object : objectOf prm src e = some (op, as)) :
    RowFinishes (Makes p (Place.binding act (hiddenName "result" p.pos)))
      (sourceRowWith (fun q _ => q) prm src posInfo p act) := by
  obtain ⟨pi, hi, stmt, scope, _, next_⟩ := position_info at'
  have here : prodAt f.body p.pos = some "set_stmt" := by simp [prodAt, at', kind]
  have stage : listStage? prm src p.fn pi.stmt p.phase = none := by simp [listStage?, stmt, kind]
  have prod := (RootTypes.rowStmt_prod f p.pos t).trans kind
  cases moves : partMove? pi.scope pi.stmt with
  | none =>
    have same : RootTypes.rowStmt f p.pos t = pi.stmt :=
      (RootTypes.rowStmt_none (by rw [← scope, ← stmt]; exact moves)).trans stmt.symm
    rw [same] at update updated right prod
    simp only [sourceRowWith, plain, fn, hi, stage, moves]
    exact stmtRow_makes prod here next_ update updated right call object
  | some m =>
    have same : RootTypes.rowStmt f p.pos t = m.stmt := RootTypes.rowStmt_some (by rw [← scope, ← stmt]; exact moves)
    rw [same] at update updated right prod
    by_cases zero : p.phase = 0
    · simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_left zero]
      exact of_holdRow fun _ => makes_off (all_one rfl (off_lit (by decide)))
    · have row : RowFinishes (Makes p (Place.binding act (hiddenName "result" p.pos))) _ := stmtRow_makes (prm := prm) (src := src) (info := posInfo) (act := act)
        (p := { p with phase := if p.phase = afterPartMove then 0 else p.phase })
        (pi := { pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope }) prod here next_ update updated right
        call object
      simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_right zero]
      simpa only [plain] using row

end Rows

end Kernel.FormsProof.SetSlot
