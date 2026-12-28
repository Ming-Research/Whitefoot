import Whitefoot.ConcurrencyProof.AtomicInside
import Whitefoot.DescribeProof.CallEdges
import Whitefoot.DescribeProof.Continued
import Whitefoot.DescribeProof.Forms.ListRows
import Whitefoot.DescribeProof.RootTypes.Arrive

/-!
# The only rows that go on at a list point (#2124)

Phase 17 packs a returned list, and at a return the phases from 20 are its
later stages. The rows of a statement go on at neither (`stmtRow_avoids`),
so an activation that stands there executed a stage of the same list last
(`sourceRow_stage`). This speaks of the machine's rows, as `list_origin`
does of the edges.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed AtomicInside (siteOf of_startTargetRow of_holdRow)

/-- The packing row of a returned list, or a later stage of one. -/
def ListPoint (f : SourceFn) (q : SourcePt) : Prop :=
  q.phase = 17 ∨ 20 ≤ q.phase ∧ prodAt f.body q.pos = some "return_stmt"

/-- The control goes on in the same function, at no point of a returned list. -/
def Avoids (f : SourceFn) (p : SourcePt) (ctl : Control SourcePt) : Prop :=
  ∀ n ∈ ctl.continuations, n.fn = p.fn ∧ ¬ ListPoint f n

section Rows

variable {prm : RowParams} {src : Source} {info : PosLookup} {act : ActId} {scope : List (String × String)}
  {fuel : Nat} {p n : SourcePt} {f g : SourceFn} {s t : Tree} {pi : PosInfo}

private def Fine (f : SourceFn) (p n : SourcePt) : Prop := n.fn = p.fn ∧ ¬ ListPoint f n

private theorem fine_small {pos : SPos} {ph : Nat} {c : Option SiteCaller} (h : ph < 17) :
    Fine f p ⟨p.fn, pos, ph, c⟩ :=
  ⟨rfl, fun bad => by
    rcases bad with bad | ⟨bad, _⟩
    · exact Nat.ne_of_lt h bad
    · exact absurd (Nat.lt_of_lt_of_le h (by decide)) (Nat.not_lt_of_ge bad)⟩

private theorem avoids_one {ctl : Control SourcePt} (on : ctl.continuations = [n]) (h : Fine f p n) :
    Avoids f p ctl := by
  intro n' mem
  rw [on, List.mem_singleton] at mem
  exact mem ▸ h

private theorem avoids_none {ctl : Control SourcePt} (on : ctl.continuations = []) : Avoids f p ctl :=
  fun _ mem => absurd (on ▸ mem) List.not_mem_nil

private theorem map_fine {A : Type} {q : A → SourcePt} {o : Option A} {r : SourcePt} (h : o.map q = some r)
    (hq : ∀ a, o = some a → Fine f p (q a)) : Fine f p r := by
  obtain ⟨a, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact hq a eq

private theorem some_fine {q r : SourcePt} (h : some q = some r) (hq : Fine f p q) : Fine f p r := by
  cases h
  exact hq

/-! ### Calls: what a call resumes at is all that its controls go on at -/

variable {Q : Control SourcePt → Prop}

theorem of_callRow {as : List (String × Tree)} {dests : List Place} {resume : Option SourcePt}
    (h : ∀ e args r, resume = some r → Q (.call e args dests r)) :
    RowFinishes Q (callRow (fun q _ => q) prm src act scope fuel g as dests resume) :=
  OwedRows.callRow_ends_at fun _ _ _ _ _ eq => h _ _ _ eq

theorem of_updateRow {u : UpdateCall} {resume : Option SourcePt}
    (h : ∀ e args dests r, resume = some r → Q (.call e args dests r)) :
    RowFinishes Q (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  cases entry : entryWith u.fn with
  | mk e ps =>
    unfold updateRow takeUpdated
    refine RowFinishes.of_withPlace fun q => ?_
    cases resume with
    | none =>
      dsimp only
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
    | some r =>
      simp only [entry]
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .finish _ (h _ _ _ _ rfl)
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .finish _ (h _ _ _ _ rfl)

/-- The controls of a call of a function with no source body: it enters the
supplied definition, calls the host or ends the execution. -/
theorem of_enterTarget {t : CallTarget} {hs : List Held} {dest : Place} {resume : Option SourcePt}
    (h : ∀ r, resume = some r → ∀ ctl : Control SourcePt, (∀ n ∈ ctl.continuations, n = r) →
      ((∃ e args, t.kind = .supplied e ∧ ctl = .call e args [dest] r) ∨
        ∃ hf ws ends, t.kind = .host hf ws ends) → Q ctl) :
    RowFinishes Q (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine RowFinishes.of_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    cases kind : t.kind with
    | supplied entry =>
      exact .finish _ (h r rfl _ (fun _ mem => List.mem_singleton.1 mem) (.inl ⟨_, _, kind, rfl⟩))
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ (h r rfl _ (fun _ mem => List.mem_singleton.1 mem) (.inr ⟨_, _, _, kind⟩))
        | exact .finish _ (h r rfl _ (fun _ mem => absurd mem List.not_mem_nil) (.inr ⟨_, _, _, kind⟩))
        | split

theorem of_apply {op : ObjectOp} {h : Held} {dest : Place}
    (hn : ∀ ctl : Control SourcePt, ctl.continuations = [n] → Q ctl) : RowFinishes Q (op.apply h dest n) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _
    | exact .finish _ (hn _ rfl)
    | (apply RowFinishes.read; intro)
    | split

private theorem of_targetRow {t : CallTarget} {as : List Tree} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → Fine f p r) :
    RowFinishes (Avoids f p) (targetRow (fun q _ => q) prm src act scope fuel t as dest resume) :=
  RowFinishes.of_withAtoms fun _ => of_enterTarget fun r eq _ on _ _ mem => on _ mem ▸ hr r eq

private theorem of_targetUpdateRow {u : TargetUpdate} {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → Fine f p r) :
    RowFinishes (Avoids f p) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  have ends : ∀ {hs dest}, RowFinishes (Avoids f p) (enterTarget (fun q _ => q) u.target hs dest resume) :=
    of_enterTarget fun r eq _ on _ _ mem => on _ mem ▸ hr r eq
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => RowFinishes.of_withAtoms fun _ => ends
  · exact .read _ _ fun _ => RowFinishes.of_withAtoms fun _ => ends

private theorem of_edge {est own : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {pos : SPos} {ph : Nat}
    (h : ∀ a, target = some a → Fine f p { fn := f.name, pos := a.1.1, phase := a.1.2 }) (name : f.name = p.fn) :
    RowFinishes (Avoids f p) (edge (fun q _ => q) prm info f act pos ph est target first own) := by
  unfold edge
  cases target with
  | none => exact .outside _
  | some a =>
    have here : Fine f p { fn := f.name, pos := (throughCompletion f.body pos ph a).1.1,
        phase := (throughCompletion f.body pos ph a).1.2 } := by
      unfold throughCompletion
      split
      · rw [name]
        exact fine_small (ph := 12) (by decide)
      · exact h a rfl
    simp only [Option.map_some]
    generalize throughCompletion f.body pos ph a = b at here
    obtain ⟨⟨q, r⟩, ps⟩ := b
    dsimp only at here ⊢
    split
    · exact .finish _ (avoids_one rfl here)
    · exact .finish _ (avoids_one rfl here)

set_option maxHeartbeats 8000000 in
/-- No row of a statement goes on at a point of a returned list. -/
theorem stmtRow_avoids (fn : src.fn? p.fn = some f) (at' : stmtAt f.body p.pos = some t)
    (same : t.stmt.prod = pi.stmt.prod) (next_ : pi.next = followingWith f.body p.pos) :
    RowFinishes (Avoids f p) (stmtRow (fun q _ => q) prm src info p act f pi) := by
  have name : f.name = p.fn := by simpa using List.find?_some fn
  have here : prodAt f.body p.pos = some pi.stmt.prod := by simp [prodAt, at', same]
  have other : ∀ k, pi.stmt.prod = k → k ≠ "return_stmt" → prodAt f.body p.pos ≠ some "return_stmt" := by
    intro k is ne eq
    rw [here, is] at eq
    exact ne (Option.some.inj eq)
  have walk : ∀ {fuel here b i} {a : Arrival}, resumeCore f.body fuel here b i = some a →
      Fine f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } := fun h =>
    fine_small (Nat.lt_trans (RootTypes.resume_between _ _ _ _ _ _ h).1 (by decide))
  have after : ∀ {a}, pi.next = some a → Fine f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } := by
    intro a h
    rw [next_] at h
    exact walk h
  have continues : ∀ {a : Arrival}, Fine f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } →
      Fine f p { fn := p.fn, pos := (stmtContinuation info f p.pos a).1.1,
        phase := (stmtContinuation info f p.pos a).1.2 } := by
    intro a h
    unfold stmtContinuation
    split
    · exact h
    · exact fine_small (ph := 1) (by decide)
  have resumed : ∀ a, pi.next = some a → Fine f p
      { fn := p.fn, pos := (stmtContinuation info f p.pos a).1.1,
        phase := (stmtContinuation info f p.pos a).1.2 } := fun a h => continues (after h)
  -- The edges.
  have edge_ : ∀ {est own first target},
      (∀ a, target = some a → Fine f p { fn := p.fn, pos := a.1.1, phase := a.1.2 }) →
      RowFinishes (Avoids f p) (edge (fun q _ => q) prm info f act p.pos p.phase est target first own) :=
    fun h => of_edge (fun a eq => by rw [name]; exact h a eq) name
  have jumpNext : ∀ {est own first}, RowFinishes (Avoids f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est pi.next first own) := edge_ fun _ h => after h
  have jumpResumed : ∀ {est own first}, RowFinishes (Avoids f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (pi.next.map (stmtContinuation info f p.pos)) first own) :=
    edge_ fun a h => by
      obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 h
      exact continues (after found)
  have tests : ∀ {k a}, testEdge f.body p.pos pi.stmt pi.next k = some a →
      Fine f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } := by
    intro k a h
    unfold testEdge at h
    split at h
    · exact walk h
    · exact after h
  have jumpTest : ∀ {est own first k}, RowFinishes (Avoids f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (testEdge f.body p.pos pi.stmt pi.next k) first own) :=
    edge_ fun _ h => tests h
  have jumpEnter : ∀ {est own first q k}, RowFinishes (Avoids f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (enterWith f.body q k) first own) :=
    edge_ fun _ h => walk h
  have jumpAfter : ∀ {est own first q}, RowFinishes (Avoids f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (followingWith f.body q) first own) :=
    edge_ fun _ h => walk h
  have jumpJoined : ∀ {est own first b ss key}, RowFinishes (Avoids f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (joinTarget f.body b ss key) first own) :=
    edge_ fun _ h => walk h
  have jumpOwn : ∀ {est own first q ph}, ph < 17 → RowFinishes (Avoids f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (some ((q, ph), [])) first own) :=
    fun small => edge_ fun a h => by cases h; exact fine_small small
  have chosen : prodAt f.body p.pos ≠ some "return_stmt" → ∀ {est k q}, testTarget info f p.pos p.phase est pi.stmt k
      (testEdge f.body p.pos pi.stmt pi.next k) = some q → Fine f p { fn := p.fn, pos := q.1.1, phase := q.1.2 } := by
    intro no est k q h
    unfold testTarget at h
    obtain ⟨a, found, eq⟩ := Option.map_eq_some_iff.1 h
    dsimp only at eq
    split at eq
    · rw [← eq]
      unfold throughCompletion
      split
      · exact fine_small (ph := 12) (by decide)
      · exact tests found
    · rw [← eq]
      refine ⟨rfl, ?_⟩
      rintro (bad | ⟨_, bad⟩)
      · have bad : 20 + k = 17 := bad
        omega
      · exact no bad
  have begins : ∀ {o hd entry}, enterWith f.body p.pos 0 = some entry → Avoids f p
      (.atomicBegin o hd { fn := p.fn, pos := entry.1.1, phase := entry.1.2 }) :=
    fun h => avoids_one rfl (walk h)
  clear edge_ tests here walk
  simp only [stmtRow]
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
         | exact jumpOwn (by first | decide | (split <;> decide)))
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       refine of_callRow fun _ _ _ eq => avoids_one rfl ?_
       first
         | exact some_fine eq (fine_small (by decide))
         | exact map_fine eq resumed
         | exact map_fine eq fun _ _ => fine_small (ph := 3) (by decide)
         | exact map_fine eq fun _ h => continues (fine_small
             (Nat.lt_trans (RootTypes.resume_between _ _ _ _ _ _ h).1 (by decide))))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       refine of_targetRow fun _ eq => ?_
       first
         | exact some_fine eq (fine_small (by decide))
         | exact map_fine eq resumed
         | exact map_fine eq fun _ h => continues (fine_small
             (Nat.lt_trans (RootTypes.resume_between _ _ _ _ _ _ h).1 (by decide))))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact of_targetUpdateRow fun _ eq => map_fine eq resumed)
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       refine of_startTargetRow fun _ _ _ _ _ eq => avoids_one rfl ?_
       first
         | exact map_fine eq resumed
         | exact map_fine eq fun _ h => after h)
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => avoids_none rfl)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact of_updateRow fun _ _ _ _ eq => avoids_one rfl (map_fine eq resumed))
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       refine of_apply fun _ on => avoids_one on ?_
       first
         | exact fine_small (by decide)
         | exact some_fine (by assumption) (fine_small (by decide))
         | exact map_fine (by assumption) resumed
         | exact map_fine (by assumption) fun _ h => continues (fine_small
             (Nat.lt_trans (RootTypes.resume_between _ _ _ _ _ _ h).1 (by decide))))
    | (with_reducible refine .finish _ ?_
       first
         | exact begins (by assumption)
         | exact avoids_none rfl
         | exact avoids_one rfl (fine_small (by decide))
         | exact avoids_one rfl (chosen (other _ (by assumption) (by decide)) (by assumption))
         | exact avoids_one rfl (map_fine (by assumption) resumed)
         | exact avoids_one rfl (map_fine (by assumption) fun _ h => after h))
    | dsimp only
    | split

/-! ### The row at a point of the source -/

/-- A row that goes on at a point of a returned list is a stage of it, and
that point is the one the stage goes on at. -/
def ComesFrom (prm : RowParams) (src : Source) (f : SourceFn) (p : SourcePt) (n : SourcePt) : Prop :=
  n.fn = p.fn ∧ (ListPoint f n → ∃ t es i second e, stmtAt f.body p.pos = some t ∧
    listStage? prm src p.fn t.stmt p.phase = some (es, i, second) ∧ es[i]? = some e ∧
    (n = { p with phase := afterListed es.length i } ∨
      n = { p with phase := 20 + 2 * i + 1 } ∧ second = false ∧
        (partMove? (scopeAt f p.pos) (.node "return_stmt" [e])).isSome = true))

private theorem listRow_comes {es : List Tree} {i : Nat} {second : Bool} (stands : stmtAt f.body p.pos = some t)
    (scope_ : pi.scope = scopeAt f p.pos)
    (stage : listStage? prm src p.fn t.stmt p.phase = some (es, i, second)) :
    RowFinishes (fun ctl => ∀ n ∈ ctl.continuations, ComesFrom prm src f p n)
      (listRow (fun q _ => q) prm src p act pi es i second) := by
  cases item : es[i]? with
  | none =>
    unfold listRow
    simp only [item]
    exact .outside _
  | some e =>
    have done : ComesFrom prm src f p { p with phase := afterListed es.length i } :=
      ⟨rfl, fun _ => ⟨t, es, i, second, e, stands, stage, item, .inl rfl⟩⟩
    have one : ∀ {ctl : Control SourcePt}, ctl.continuations = [{ p with phase := afterListed es.length i }] →
        ∀ n ∈ ctl.continuations, ComesFrom prm src f p n := by
      intro ctl on n mem
      rw [on, List.mem_singleton] at mem
      exact mem ▸ done
    have held : ∀ {move}, partMove? pi.scope (.node "return_stmt" [e]) = some move → ¬ second = true →
        ComesFrom prm src f p { p with phase := 20 + 2 * i + 1 } := by
      intro move moves first
      rw [scope_] at moves
      exact ⟨rfl, fun _ => ⟨t, es, i, second, e, stands, stage, item,
        .inr ⟨rfl, Bool.eq_false_iff.2 first, by rw [moves]; rfl⟩⟩⟩
    unfold listRow
    simp only [item]
    repeat' first
      | exact .outside _
      | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
         refine of_callRow fun _ _ _ eq => ?_
         cases eq
         exact one rfl)
      | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
         refine RowFinishes.of_withAtoms fun _ => of_enterTarget fun r eq ctl on _ n mem => ?_
         cases eq
         exact on n mem ▸ done)
      | (with_reducible show RowFinishes _ (holdRow _ _ _ _ _ _ _ _)
         refine of_holdRow fun _ n mem => ?_
         obtain rfl := List.mem_singleton.1 mem
         exact held (by assumption) (by assumption))
      | exact of_apply fun _ on => one on
      | exact .write _ _ _ (.finish _ (one rfl))
      | (apply RowFinishes.of_withAtom; intro)
      | (apply RowFinishes.of_withExpr; intro)
      | dsimp only
      | split

theorem sourceRow_stage (fn : src.fn? p.fn = some f) (plain : p.caller = none) :
    RowFinishes (fun ctl => ∀ n ∈ ctl.continuations, ComesFrom prm src f p n)
      (sourceRowWith (fun q _ => q) prm src posInfo p act) := by
  have away : ∀ {ctl}, Avoids f p ctl → ∀ n ∈ ctl.continuations, ComesFrom prm src f p n :=
    fun h n mem => ⟨(h n mem).1, fun bad => absurd bad (h n mem).2⟩
  cases at' : stmtAt f.body p.pos with
  | none =>
    have hi : posInfo f p.pos = none := by simp [posInfo, at']
    simp only [sourceRowWith, plain, fn, hi]
    exact .outside _
  | some t =>
    obtain ⟨pi, hi, stmt, scope, _, next_⟩ := position_info at'
    cases stage : listStage? prm src p.fn pi.stmt p.phase with
    | some found =>
      obtain ⟨es, i, second⟩ := found
      simp only [sourceRowWith, plain, fn, hi, stage]
      exact listRow_comes at' scope (by rw [← stmt]; exact stage)
    | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, fn, hi, stage, moves]
        exact (stmtRow_avoids fn at' (by rw [stmt]) next_).mono fun _ => away
      | some m =>
        by_cases zero : p.phase = 0
        · simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_left zero]
          exact of_holdRow fun _ => away (avoids_one rfl (fine_small (by decide)))
        · have row := stmtRow_avoids (prm := prm) (info := posInfo) (act := act)
            (p := { p with phase := if p.phase = afterPartMove then 0 else p.phase })
            (pi := { pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope }) fn at'
            (by
              have carried : SourceStarts.Carries pi.scope pi.stmt m.stmt := .inr ⟨m, moves, rfl⟩
              rw [← stmt]
              exact carried.prod.symm) next_
          simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_right zero]
          simpa only [plain] using row.mono fun _ => away

end Rows

end Kernel.FormsProof.ListStage
