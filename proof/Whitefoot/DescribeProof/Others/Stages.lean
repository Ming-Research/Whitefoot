module

public import Whitefoot.DescribeProof.Forms.AtomicPhases
public import Whitefoot.DescribeProof.Others.Nesting
public import Whitefoot.ConcurrencyProof.ControlEntries
public import Whitefoot.ConcurrencyProof.OwedRows

/-!
# The rows while an atomic statement is open

A row goes on at a point where an atomic statement is open only from such a point
of the same statement, or by beginning it; and a row that completes a statement
goes on where none is open (`sourceRow_leads`). A point's phase says which: at an
atomic statement it is the first, the call of the guard or its test, the block's end
or the point after it, and at a
completion on the way out of a block the statement leaves the block (`Stage`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the construct table's rows.
-/

@[expose] public section


namespace Kernel.DescribeProof.AtomicPoints

open _root_.Kernel.DescribeProof.Formed
open OwedRows (Supplies fn_self callOf_fn spawnOf_fn updateOf_fn instance_supplies bound_supplies update_supplies
  callRow_ends_at listStage_return entry_shape)
open AtomicInside (entries)

variable {body : List Tree} {pos : SPos}

/-! ## What a phase says of its statement -/

/-- What the phase of a point says of its statement, as far as atomic statements
go. -/
structure Stage (body : List Tree) (q : SPos) (ph : Nat) : Prop where
  own : AtomicAt body q → ph = 0 ∨ ph = 2 ∨ ph = 3 ∨ ph = 7 ∨ ph = 8
  ends : ph = 7 → AtomicAt body q
  leaves : ph = 12 ∨ ph = 13 → (∃ a, atomicAround body q = some a) ∧
    (prodAt body q = some "return_stmt" ∨ prodAt body q = some "let_stmt" ∨
      ∃ t, wayOut body q = some t ∧ leavesAtomic body q t.1.1 t.1.2 = true)

theorem Plain.stage {q : SPos} {ph : Nat} (h : Plain body q ph) : Stage body q ph := by
  rcases h with rfl | ⟨phases, no⟩ | ⟨rfl, at'⟩
  · exact ⟨fun _ => .inl rfl, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun at' => absurd at' no, fun h => by omega, fun h => by omega⟩
  · exact ⟨fun _ => .inr (.inr (.inr (.inl rfl))), fun _ => at', fun h => by omega⟩

/-- A phase of a statement that is no atomic one. -/
theorem stage_own {ph : Nat} (no : ¬ AtomicAt body pos) (ne : ph ≠ 7 ∧ ph ≠ 12 ∧ ph ≠ 13) : Stage body pos ph :=
  ⟨fun at' => absurd at' no, fun h => absurd h ne.1, fun h => by omega⟩

/-- Where an edge of the statement at `pos` goes, before a completion on the way. -/
structure Aim (body : List Tree) (pos : SPos) (a : Arrival) : Prop where
  stage : Stage body a.1.1 a.1.2
  back : ∀ b, Open body b a.1.1 a.1.2 → Around body b pos
  way : leavesAtomic body pos a.1.1 a.1.2 = false ∨ wayOut body pos = some a

theorem aim_follow {s : Tree} {a : Arrival} (at' : stmtAt body pos = some s) (h : followingWith body pos = some a) :
    Aim body pos a :=
  ⟨(follow_lands h).1.stage, fun _ o => follow_open (ne_nil_of_odd (stmtAt_length _ _ _ at')) h o,
    .inl (OwedJoins.following_stays at' h)⟩

theorem aim_enter {s : Tree} {k : Nat} {a : Arrival} (at' : stmtAt body pos = some s) (no : ¬ AtomicAt body pos)
    (h : enterWith body pos k = some a) : Aim body pos a := by
  refine ⟨(enter_lands h).1.stage, fun b o => ?_, .inl (OwedJoins.enter_stays at' h)⟩
  rcases enter_open (stmtAt_length _ _ _ at') h o with around | ⟨rfl, atomic⟩
  · exact around
  · exact absurd atomic no

theorem aim_join {s : Tree} {ss : List Tree} {key : Option Nat} {a : Arrival} (at' : stmtAt body pos = some s)
    (h : joinTarget body pos.dropLast ss key = some a) : Aim body pos a := by
  have lands : Lands body pos.dropLast a.1 := resume_lands _ _ _ _ _ h
  exact ⟨lands.1.stage, fun _ o => join_open (ne_nil_of_odd (stmtAt_length _ _ _ at')) h o,
    .inl (OwedJoins.target_stays at' h)⟩

/-- At a statement that is no atomic one the open atomic statements are around it. -/
theorem open_apart {b : SPos} {ph : Nat} (h : Open body b pos ph) (no : ¬ AtomicAt body pos) : Around body b pos := by
  rcases h.2 with around | ⟨rfl, _, atomic⟩
  · exact around
  · exact absurd atomic no

theorem open_other {b : SPos} {ph : Nat} (h : Open body b pos ph) (ne : ph ≠ 2 ∧ ph ≠ 3 ∧ ph ≠ 7) :
    Around body b pos := by
  rcases h.2 with around | ⟨_, held, _⟩
  · exact around
  · omega

theorem aim_own {s : Tree} {ph : Nat} {passed : List Passed} (at' : stmtAt body pos = some s)
    (no : ¬ AtomicAt body pos) (ne : ph ≠ 7 ∧ ph ≠ 12 ∧ ph ≠ 13) : Aim body pos ((pos, ph), passed) :=
  ⟨stage_own no ne, fun _ o => open_apart o no, .inl (own_stays at' ph)⟩

theorem aim_out {a : Arrival} (h : wayOut body pos = some a) : Aim body pos a :=
  ⟨(wayOut_plain h).stage, fun _ o => wayOut_open h o, .inr h⟩

/-- A return goes to the completion of the atomic statement around it. -/
theorem aim_twelve {s : Tree} {passed : List Passed} (at' : stmtAt body pos = some s)
    (around : (atomicAround body pos).isSome = true)
    (prod : s.stmt.prod = "return_stmt" ∨ s.stmt.prod = "let_stmt") : Aim body pos ((pos, 12), passed) := by
  have here : prodAt body pos = some s.stmt.prod := by simp [prodAt, at']
  have no : ¬ AtomicAt body pos := by
    intro atomic
    unfold AtomicAt at atomic
    rw [here] at atomic
    have atomic := Option.some.inj atomic
    rcases prod with prod | prod <;> rw [prod] at atomic <;> exact absurd atomic (by decide)
  refine ⟨⟨fun atomic => absurd atomic no, fun h => ?_, fun _ => ⟨Option.isSome_iff_exists.1 around, ?_⟩⟩,
    fun _ o => open_apart o no, .inl (own_stays at' 12)⟩
  · have h : (12 : Nat) = 7 := h
    omega
  · show prodAt body pos = _ ∨ prodAt body pos = _ ∨ _
    rw [here]
    rcases prod with prod | prod
    · exact .inl (by rw [prod])
    · exact .inr (.inl (by rw [prod]))

/-- Where an edge arrives, completing the statement it leaves on the way. -/
theorem Aim.through {a : Arrival} {ph : Nat} (h : Aim body pos a) (live : closedPhase ph = false) :
    Stage body (throughCompletion body pos ph a).1.1 (throughCompletion body pos ph a).1.2 ∧
      ∀ b, Open body b (throughCompletion body pos ph a).1.1 (throughCompletion body pos ph a).1.2 →
        Open body b pos ph := by
  unfold throughCompletion
  split
  · rename_i both
    have leaves : leavesAtomic body pos a.1.1 a.1.2 = true := (Bool.and_eq_true_iff.1 both).2
    have out : wayOut body pos = some a := h.way.resolve_left (by rw [leaves]; decide)
    obtain ⟨c, around⟩ : ∃ c, atomicAround body pos = some c := by
      cases eq : atomicAround body pos with
      | some c => exact ⟨c, rfl⟩
      | none => simp [leavesAtomic, eq] at leaves
    refine ⟨⟨fun atomic => absurd atomic (wayOut_not_atomic out), fun h => ?_,
      fun _ => ⟨⟨c, around⟩, .inr (.inr ⟨a, out, leaves⟩)⟩⟩, fun b o => ⟨live, .inl ?_⟩⟩
    · have h : (12 : Nat) = 7 := h
      omega
    · exact open_apart o (wayOut_not_atomic out)
  · exact ⟨h.stage, fun b o => ⟨live, .inl (h.back b o)⟩⟩

/-! ## Where a row leads -/

/-- The control neither waits for joins or members nor begins or completes an atomic
statement. -/
def Passes {P : Type} : Control P → Prop
  | .join _ => False
  | .joinOne _ _ => False
  | .overlap _ _ _ => False
  | .atomicBegin _ _ _ => False
  | .atomicEnd _ => False
  | _ => True

/-- The point `n` of the same activation, where an atomic statement is open only if
it is at `p`. -/
structure To (f : SourceFn) (p n : SourcePt) : Prop where
  fn : n.fn = p.fn
  caller : n.caller = none
  stage : Stage f.body n.pos n.phase
  back : ∀ b, Open f.body b n.pos n.phase → Open f.body b p.pos p.phase

/-- At a point where an activation begins no atomic statement is open. -/
def Shut (src : Source) (e : SourcePt) : Prop :=
  ∀ f, src.fn? e.fn = some f → Stage f.body e.pos e.phase ∧ ∀ b, ¬ Open f.body b e.pos e.phase

/-- What a control of the row at `p` does with the atomic statements open there. -/
structure Leads (src : Source) (f : SourceFn) (p : SourcePt) (ctl : Control SourcePt) : Prop where
  goes : ∀ n ∈ ctl.continuations, n.fn = p.fn ∧ n.caller = none ∧ Stage f.body n.pos n.phase ∧
    ∀ b, Open f.body b n.pos n.phase → (Open f.body b p.pos p.phase ∧ ∀ q, ctl ≠ .atomicEnd q) ∨
      (p.pos = b ∧ p.phase = 0 ∧ AtomicAt f.body b ∧ ∃ o hd, ctl = .atomicBegin o hd n)
  ends : ∀ n, ctl = .atomicEnd n → ∃ b, Open f.body b p.pos p.phase
  waits : ∀ n, (ctl = .join n ∨ (∃ d, ctl = .joinOne d n) ∨ ∃ ms cs, ctl = .overlap ms cs n) → ∀ b, Open f.body b p.pos p.phase →
    Open f.body b n.pos n.phase
  begins : ∀ e ∈ entries ctl, Shut src e
  first : ∀ o hd n, ctl = .atomicBegin o hd n → p.phase = 0 ∧ AtomicAt f.body p.pos

variable {prm : RowParams} {src : Source} {info : PosLookup} {act : ActId} {scope : List (String × String)}
  {fuel : Nat} {p n : SourcePt} {f g : SourceFn} {s t : Tree} {pi : PosInfo}

theorem leads_passing {ctl : Control SourcePt} (on : ∀ n ∈ ctl.continuations, To f p n) (passes : Passes ctl)
    (begins : ∀ e ∈ entries ctl, Shut src e) : Leads src f p ctl := by
  refine ⟨fun n mem => ⟨(on n mem).fn, (on n mem).caller, (on n mem).stage,
    fun b o => .inl ⟨(on n mem).back b o, fun q eq => ?_⟩⟩, fun n eq => ?_, fun n eq => ?_, begins,
    fun o hd n eq => ?_⟩
  · rw [eq] at passes
    exact passes.elim
  · rw [eq] at passes
    exact passes.elim
  · rcases eq with eq | ⟨d, eq⟩ | ⟨ms, cs, eq⟩ <;> rw [eq] at passes <;> exact passes.elim
  · rw [eq] at passes
    exact passes.elim

theorem leads_one {ctl : Control SourcePt} (on : ctl.continuations = [n]) (passes : Passes ctl)
    (none_ : entries ctl = []) (h : To f p n) : Leads src f p ctl := by
  refine leads_passing (fun n' mem => ?_) passes fun e mem => ?_
  · rw [on, List.mem_singleton] at mem
    rw [mem]
    exact h
  · rw [none_] at mem
    cases mem

theorem leads_entering {ctl : Control SourcePt} {e : SourcePt} (on : ctl.continuations = [n]) (passes : Passes ctl)
    (one : entries ctl = [e]) (h : To f p n) (shut : Shut src e) : Leads src f p ctl := by
  refine leads_passing (fun n' mem => ?_) passes fun e' mem => ?_
  · rw [on, List.mem_singleton] at mem
    rw [mem]
    exact h
  · rw [one, List.mem_singleton] at mem
    rw [mem]
    exact shut

theorem leads_none {ctl : Control SourcePt} (on : ctl.continuations = []) (passes : Passes ctl)
    (begins : ∀ e ∈ entries ctl, Shut src e) : Leads src f p ctl :=
  leads_passing (fun _ mem => absurd (on ▸ mem) List.not_mem_nil) passes begins

theorem leads_wait {ctl : Control SourcePt} (on : ctl.continuations = [n]) (none_ : entries ctl = [])
    (other : ∀ q, ctl ≠ .atomicEnd q) (none_first : ∀ o hd q, ctl ≠ .atomicBegin o hd q) (h : To f p n)
    (stays : ∀ b, Open f.body b p.pos p.phase → Open f.body b n.pos n.phase) : Leads src f p ctl := by
  refine ⟨fun n' mem => ?_, fun n' eq => absurd eq (other n'), fun n' eq b o => ?_, fun e mem => ?_,
    fun o hd q eq => absurd eq (none_first o hd q)⟩
  · rw [on, List.mem_singleton] at mem
    rw [mem]
    exact ⟨h.fn, h.caller, h.stage, fun b o => .inl ⟨h.back b o, other⟩⟩
  · have same : n' = n := by
      rcases eq with eq | ⟨d, eq⟩ | ⟨ms, cs, eq⟩ <;> rw [eq] at on <;> exact (List.cons.inj on).1
    rw [same]
    exact stays b o
  · rw [none_] at mem
    cases mem

theorem map_to {A : Type} {q : A → SourcePt} {o : Option A} {r : SourcePt} (h : o.map q = some r)
    (hq : ∀ a, o = some a → To f p (q a)) : To f p r := by
  obtain ⟨a, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact hq a eq

theorem some_to {q r : SourcePt} (h : some q = some r) (hq : To f p q) : To f p r := by
  cases h
  exact hq

/-- A function's first point. -/
theorem entry_shut {e : SourcePt} {ps : List Passed} (found : src.fn? g.name = some g) (h : entryWith g = (e, ps)) :
    Shut src e := by
  obtain ⟨name, zero, _⟩ := entry_shape h
  intro f' fn'
  rw [name, found] at fn'
  cases fn'
  refine ⟨⟨fun _ => .inl zero, fun h => by omega, fun h => by omega⟩, fun b o => ?_⟩
  have around := open_other o (by omega)
  have odd := around.1.odd
  unfold entryWith at h
  split at h
  · rename_i pos ph more arr
    cases h
    have lands : Lands g.body [] (pos, ph) := resume_lands _ _ _ _ _ arr
    have plain : Open g.body b pos ph := ⟨lands.1.notClosed, .inl around⟩
    have none_ := List.prefix_nil.1 (lands.2 b plain).2
    rw [none_] at odd
    cases odd
  · cases h
    have le := around.2.1.length_le
    have ne := around.2.2
    have one : b.length = ([0] : SPos).length := by
      simp only [List.length_singleton] at le ⊢
      omega
    exact ne (around.2.1.eq_of_length one)

theorem supplied_shut {t : CallTarget} (supplies : Supplies src t) {e : SourcePt} (kind : t.kind = .supplied e) :
    Shut src e := by
  intro f' found
  rw [(supplies e kind).2.2] at found
  cases found

theorem of_callRow (found : src.fn? g.name = some g) {as : List (String × Tree)} {dests : List Place} {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → To f p r) :
    RowFinishes (Leads src f p) (callRow (fun q _ => q) prm src act scope fuel g as dests resume) :=
  callRow_ends_at fun _ _ _ r entry eq => leads_entering rfl trivial rfl (hr r eq) (entry_shut found entry)

theorem of_updateRow {u : UpdateCall} (found : src.fn? u.fn.name = some u.fn) {resume : Option SourcePt} (hr : ∀ r, resume = some r → To f p r) :
    RowFinishes (Leads src f p) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  cases entry : entryWith u.fn with
  | mk e ps =>
    unfold updateRow takeUpdated
    apply RowFinishes.of_withPlace
    intro q
    cases resume with
    | none =>
      dsimp only
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
    | some r =>
      have ends : ∀ args ps', RowFinishes (Leads src f p) (.finish (.call e args ps' r)) := fun _ _ =>
        .finish _ (leads_entering rfl trivial rfl (hr r rfl) (entry_shut found entry))
      simp only [entry]
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _

theorem of_enterTarget {t : CallTarget} (supplies : Supplies src t) {hs : List Held} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → To f p r) :
    RowFinishes (Leads src f p) (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine RowFinishes.of_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    have back := hr r rfl
    cases kind : t.kind with
    | supplied entry => exact .finish _ (leads_entering rfl trivial rfl back (supplied_shut supplies kind))
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ (leads_one rfl trivial rfl back)
        | exact .finish _ (leads_none rfl trivial fun _ mem => absurd mem List.not_mem_nil)
        | split

theorem of_targetRow {t : CallTarget} (supplies : Supplies src t) {as : List Tree} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → To f p r) :
    RowFinishes (Leads src f p) (targetRow (fun q _ => q) prm src act scope fuel t as dest resume) :=
  RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr

theorem of_targetUpdateRow {u : TargetUpdate} (supplies : Supplies src u.target) {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → To f p r) :
    RowFinishes (Leads src f p) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr
  · exact .read _ _ fun _ => RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr

theorem of_apply {op : ObjectOp} {h : Held} {dest : Place} (hn : To f p n) :
    RowFinishes (Leads src f p) (op.apply h dest n) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _
    | exact .finish _ (leads_one rfl trivial rfl hn)
    | (apply RowFinishes.read; intro)
    | split

theorem of_edge {est own : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {pos : SPos} {ph : Nat}
    (h : ∀ a, target = some a → To f p
      { fn := f.name, pos := (throughCompletion f.body pos ph a).1.1,
        phase := (throughCompletion f.body pos ph a).1.2 }) :
    RowFinishes (Leads src f p) (edge (fun q _ => q) prm info f act pos ph est target first own) := by
  unfold edge
  cases target with
  | none => exact .outside _
  | some a =>
    have here := h a rfl
    simp only [Option.map_some]
    generalize throughCompletion f.body pos ph a = b at here
    obtain ⟨⟨q, r⟩, ps⟩ := b
    dsimp only at here ⊢
    split
    · exact .finish _ (leads_one rfl trivial rfl here)
    · exact .finish _ (leads_one rfl trivial rfl here)

/-! ## The rows of a statement -/

set_option maxHeartbeats 8000000 in
/-- Each row of a statement at a phase that completes no atomic statement, and that is
neither the call of a guard nor its test, goes on at a
point where one is open only from such a point, or by beginning the statement. -/
theorem stmtRow_leads (texts : ReaderTexts prm src) (fn : src.fn? p.fn = some f) (plain : p.caller = none)
    (at' : stmtAt f.body p.pos = some t) (carried : SourceStarts.Carries scope t.stmt pi.stmt)
    (stage : Stage f.body p.pos p.phase) (next_ : pi.next = followingWith f.body p.pos)
    (four : p.phase ≠ 4) (nine : p.phase ≠ 9) (thirteen : p.phase ≠ 13) (fourteen : p.phase ≠ 14)
    (seven : p.phase ≠ 7) (twelve : p.phase ≠ 12) (eight : p.phase ≠ 8)
    (guard : pi.stmt.prod = "atomic_stmt" → p.phase ≠ 2 ∧ p.phase ≠ 3) :
    RowFinishes (Leads src f p) (stmtRow (fun q _ => q) prm src info p act f pi) := by
  have name : f.name = p.fn := by simpa using List.find?_some fn
  have same : pi.stmt.prod = t.stmt.prod := carried.prod
  have here : prodAt f.body p.pos = some pi.stmt.prod := by simp [prodAt, at', same]
  have live : closedPhase p.phase = false := by simp [closedPhase, four, nine, thirteen, fourteen]
  have even := OwedJoins.statement_even at'
  have other : ∀ k, pi.stmt.prod = k → k ≠ "atomic_stmt" → ¬ AtomicAt f.body p.pos := by
    intro k is ne eq
    unfold AtomicAt at eq
    rw [here, is] at eq
    exact ne (Option.some.inj eq)
  have late : ∀ k, p.phase = k → (k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 7 ∧ k ≠ 8) → ¬ AtomicAt f.body p.pos := by
    intro k is ne eq
    have fit : p.phase = 0 ∨ p.phase = 2 ∨ p.phase = 3 ∨ p.phase = 7 ∨ p.phase = 8 := stage.own eq
    omega
  -- The points the row goes on at.
  have own : ¬ AtomicAt f.body p.pos → ∀ {ph : Nat}, (ph ≠ 7 ∧ ph ≠ 12 ∧ ph ≠ 13) → To f p { p with phase := ph } :=
    fun no _ ne => ⟨rfl, plain, stage_own no ne, fun _ o => ⟨live, .inl (open_apart o no)⟩⟩
  have goes : ∀ {a : Arrival}, Aim f.body p.pos a → To f p { fn := p.fn, pos := a.1.1, phase := a.1.2 } :=
    fun h => ⟨rfl, rfl, h.stage, fun b o => ⟨live, .inl (h.back b o)⟩⟩
  have after : ∀ {a}, pi.next = some a → Aim f.body p.pos a := by
    intro a h
    rw [next_] at h
    exact aim_follow at' h
  have continues : ¬ AtomicAt f.body p.pos → ∀ {a}, Aim f.body p.pos a →
      Aim f.body p.pos (stmtContinuation info f p.pos a) := by
    intro no a h
    unfold stmtContinuation
    split
    · exact h
    · exact aim_own at' no (by decide)
  have resumed : ¬ AtomicAt f.body p.pos → ∀ a, pi.next = some a → To f p
      { fn := p.fn, pos := (stmtContinuation info f p.pos a).1.1,
        phase := (stmtContinuation info f p.pos a).1.2 } := fun no a h => goes (continues no (after h))
  have given : pi.stmt.prod = "give_stmt" → ∀ {q : SPos} {x : String}, enclosingInit f.body p.pos = some (q, x) →
      ∀ {a}, followingWith f.body q = some a → Aim f.body p.pos a := by
    intro prod q x init a h
    refine aim_out ?_
    have prod : t.stmt.prod = "give_stmt" := same.symm.trans prod
    unfold wayOut
    simp only [at', Option.bind_some, prod, init, h] <;> simp
  -- The edges.
  have edge_ : ∀ {est own first target}, (∀ a, target = some a → Aim f.body p.pos a) →
      RowFinishes (Leads src f p) (edge (fun q _ => q) prm info f act p.pos p.phase est target first own) :=
    fun h => of_edge fun a eq => ⟨name, rfl, ((h a eq).through live).1, ((h a eq).through live).2⟩
  have jumpNext : ∀ {est own first},
      RowFinishes (Leads src f p) (edge (fun q _ => q) prm info f act p.pos p.phase est pi.next first own) :=
    edge_ fun a h => after h
  have jumpResumed : ¬ AtomicAt f.body p.pos → ∀ {est own first}, RowFinishes (Leads src f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (pi.next.map (stmtContinuation info f p.pos)) first own) :=
    fun no => edge_ fun a h => by
      obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 h
      exact continues no (after found)
  have tests : ¬ AtomicAt f.body p.pos → ∀ {k a}, testEdge f.body p.pos pi.stmt pi.next k = some a →
      Aim f.body p.pos a := by
    intro no k a h
    unfold testEdge at h
    split at h
    · exact aim_enter at' no h
    · exact after h
  have jumpTest : 20 ≤ p.phase → ∀ {est own first k}, RowFinishes (Leads src f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (testEdge f.body p.pos pi.stmt pi.next k) first own) :=
    fun later => edge_ fun a h => tests (late _ rfl (by omega)) h
  have jumpEnter : ¬ AtomicAt f.body p.pos → ∀ {est own first k}, RowFinishes (Leads src f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (enterWith f.body p.pos k) first own) :=
    fun no => edge_ fun a h => aim_enter at' no h
  have jumpGive : pi.stmt.prod = "give_stmt" → ∀ {q x}, enclosingInit f.body p.pos = some (q, x) →
      ∀ {est own first}, RowFinishes (Leads src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (followingWith f.body q) first own) :=
    fun prod _ _ init => edge_ fun a h => given prod init h
  have jumpBreak : pi.stmt.prod = "break_stmt" → ∀ {q}, enclosingLoop f.body p.pos (labelOf pi.stmt.kids) = some q →
      ∀ {est own first}, RowFinishes (Leads src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (followingWith f.body q) first own) := by
    intro prod q loop est own first
    have prod : t.stmt.prod = "break_stmt" := same.symm.trans prod
    rw [OwedRows.still carried (by simp [rowExprs, prod])] at loop
    refine edge_ fun a h => aim_out ?_
    unfold wayOut
    simp only [at', Option.bind_some, prod, loop, h, ↓reduceIte]
  have jumpContinue : pi.stmt.prod = "continue_stmt" →
      ∀ {q}, enclosingLoop f.body p.pos (labelOf pi.stmt.kids) = some q → ∀ {est own first target},
      (∀ a, target = some a → (if (stmtAt f.body q).map (·.stmt.prod) == some "for_stmt" then
        some (((q, 3), []) : Arrival) else enterWith f.body q 0) = some a) → RowFinishes (Leads src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est target first own) := by
    intro prod q loop est own first target h
    have prod : t.stmt.prod = "continue_stmt" := same.symm.trans prod
    rw [OwedRows.still carried (by simp [rowExprs, prod])] at loop
    refine edge_ fun a eq => aim_out ?_
    have ne : ¬ (t.stmt.prod = "break_stmt") := by rw [prod]; decide
    unfold wayOut
    simp only [at', Option.bind_some, ite_eq_right ne, ite_eq_left prod, loop]
    exact h a eq
  have jumpJoined : ∀ {ss key est own first}, RowFinishes (Leads src f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (joinTarget f.body p.pos.dropLast ss key) first own) :=
    edge_ fun a h => aim_join at' h
  have toTwelve : (atomicAround f.body p.pos).isSome = true →
      (pi.stmt.prod = "return_stmt" ∨ pi.stmt.prod = "let_stmt") → ∀ {est own first}, RowFinishes (Leads src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (some ((p.pos, 12), [])) first own) :=
    fun around prod => edge_ fun a eq => by
      cases eq
      exact aim_twelve at' around (prod.imp same.symm.trans same.symm.trans)
  have chosen : ¬ AtomicAt f.body p.pos → ∀ {est k q}, testTarget info f p.pos p.phase est pi.stmt k
      (testEdge f.body p.pos pi.stmt pi.next k) = some q → To f p { fn := p.fn, pos := q.1.1, phase := q.1.2 } := by
    intro no est k q h
    unfold testTarget at h
    obtain ⟨a, found, eq⟩ := Option.map_eq_some_iff.1 h
    dsimp only at eq
    split at eq
    · rw [← eq]
      exact ⟨rfl, rfl, ((tests no found).through live).1, ((tests no found).through live).2⟩
    · rw [← eq]
      exact goes (aim_own at' no (by unfold leavePhase; omega))
  -- The joins.
  have alone : ¬ (atomicAround f.body p.pos).isSome = true → ∀ b, ¬ Around f.body b p.pos := by
    intro none_ b around
    obtain ⟨c, found⟩ := around_some around
    exact none_ (by rw [found]; rfl)
  have joinAll : ¬ (atomicAround f.body p.pos).isSome = true → ¬ AtomicAt f.body p.pos → ∀ {ph : Nat},
      (ph ≠ 7 ∧ ph ≠ 12 ∧ ph ≠ 13) → Leads src f p (.join { p with phase := ph }) := fun none_ no _ ne =>
    leads_wait rfl rfl (fun _ eq => by cases eq) (fun _ _ _ eq => by cases eq) (own no ne) fun b o =>
      absurd (open_apart o no) (alone none_ b)
  have joinSix : p.phase = 5 → ∀ {d}, Leads src f p (.joinOne d { p with phase := 6 }) := fun five _ =>
    leads_wait rfl rfl (fun _ eq => by cases eq) (fun _ _ _ eq => by cases eq)
      (own (late 5 five (by decide)) (by decide)) fun b o =>
      ⟨rfl, .inl (open_apart o (late 5 five (by decide)))⟩
  have joined : ¬ AtomicAt f.body p.pos → ∀ {ss : List Tree} {d : String × List Tree}, spawnBinding? pi.stmt = some d →
      blockAt f.body p.pos.dropLast = some ss → ∀ {key a j more dest},
        (joinsAt f.body p.pos.dropLast ss key).dropWhile (· != p.pos.getLast?.getD 0) = a :: j :: more →
          Leads src f p (.joinOne dest { p with pos := p.pos.dropLast ++ [j], phase := 5 }) := by
    intro no ss d _ block key a j more dest chain
    have mem : j ∈ joinsAt f.body p.pos.dropLast ss key := by
      refine (List.dropWhile_sublist (fun i => i != p.pos.getLast?.getD 0)).subset ?_
      rw [chain]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have odd := stmtAt_length _ _ _ at'
    refine leads_wait rfl rfl (fun _ eq => by cases eq) (fun _ _ _ eq => by cases eq) ⟨rfl, plain, Plain.stage (.inr (.inl
      ⟨.inr (.inr (.inr rfl)), join_not_atomic block mem⟩)), fun b o => ⟨live, .inl ?_⟩⟩ fun b o => ⟨rfl, .inl ?_⟩
    · have around : Around f.body b (p.pos.dropLast ++ [j]) := open_apart o (join_not_atomic block mem)
      exact ⟨around.1, dropLast_strict (ne_nil_of_odd odd) (prefix_snoc around.2.1 around.2.2)⟩
    · have around := open_apart o no
      have pre : b <+: p.pos.dropLast := (List.prefix_append b [0]).trans (around.inBlock at')
      refine ⟨around.1, pre.trans (List.prefix_append _ _), fun eq => ?_⟩
      have := pre.length_le
      rw [eq, List.length_append, List.length_singleton] at this
      omega
  have joins : ¬ AtomicAt f.body p.pos → ∀ {x chain key}, AtomicInside.siteOf f.body p.pos pi.stmt = some (x, chain, key) → ∀ {a j more dest},
      chain.dropWhile (· != p.pos.getLast?.getD 0) = a :: j :: more →
        Leads src f p (.joinOne dest { p with pos := p.pos.dropLast ++ [j], phase := 5 }) := by
    intro no x chain key site a j more dest eq
    unfold AtomicInside.siteOf at site
    split at site
    · rename_i binds block
      cases site
      exact joined no binds block eq
    · cases site
  have evaluates : pi.stmt.prod = "atomic_stmt" → ∀ {o hd},
      Leads src f p (.atomicBegin o hd { p with phase := guardCallPhase }) := by
    intro prod o hd
    have atomic : AtomicAt f.body p.pos := by
      unfold AtomicAt
      rw [here, prod]
    have zero : p.phase = 0 := by
      have := stage.own atomic
      have := guard prod
      omega
    refine ⟨fun n' mem => ?_, fun n' eq => by (cases eq), fun n' eq => ?_, fun e mem => absurd mem List.not_mem_nil,
      fun _ _ _ _ => ⟨zero, atomic⟩⟩
    · obtain rfl := List.mem_singleton.1 mem
      refine ⟨rfl, plain, ⟨fun _ => .inr (.inl rfl), fun h => ?_, fun h => ?_⟩, fun b o' => ?_⟩
      · have h : (2 : Nat) = 7 := h
        omega
      · have h : (2 : Nat) = 12 ∨ (2 : Nat) = 13 := h
        omega
      · rcases o'.2 with around | ⟨same, _, atomic⟩
        · exact .inl ⟨⟨live, .inl around⟩, fun q eq => by cases eq⟩
        · exact .inr ⟨same.symm, zero, atomic, o, hd, rfl⟩
    · rcases eq with eq | ⟨d, eq⟩ | ⟨ms, cs, eq⟩ <;> cases eq
  have begins : pi.stmt.prod = "atomic_stmt" → ∀ {o hd entry}, enterWith f.body p.pos 0 = some entry → Leads src f p
      (.atomicBegin o hd { fn := p.fn, pos := entry.1.1, phase := entry.1.2 }) := by
    intro prod o hd entry h
    have atomic : AtomicAt f.body p.pos := by
      unfold AtomicAt
      rw [here, prod]
    have zero : p.phase = 0 := by
      have := stage.own atomic
      have := guard prod
      omega
    refine ⟨fun n' mem => ?_, fun n' eq => by (cases eq), fun n' eq => ?_, fun e mem => absurd mem List.not_mem_nil,
      fun _ _ _ _ => ⟨zero, atomic⟩⟩
    · obtain rfl := List.mem_singleton.1 mem
      refine ⟨rfl, rfl, (enter_lands h).1.stage, fun b o' => ?_⟩
      rcases enter_open (stmtAt_length _ _ _ at') h o' with around | ⟨same, atomic⟩
      · exact .inl ⟨⟨live, .inl around⟩, fun q eq => by cases eq⟩
      · exact .inr ⟨same.symm, zero, atomic, o, hd, rfl⟩
    · rcases eq with eq | ⟨d, eq⟩ | ⟨ms, cs, eq⟩ <;> cases eq
  have shut : ∀ {ctl : Control SourcePt}, ctl.continuations = [] → Passes ctl → entries ctl = [] → Leads src f p ctl :=
    fun on passes none_ => leads_none on passes fun _ mem => absurd (none_ ▸ mem) List.not_mem_nil
  have selfFound : src.fn? f.name = some f := by rw [name]; exact fn
  clear edge_ tests here
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun later => jumpTest later) (fun _ => ?_)
  -- Each goal is a row, whose head says which of the facts above can close it.
  repeat' first
    | with_reducible exact .outside _
    | exact absurd (by assumption) (guard (by assumption)).1
    | exact absurd (by assumption) (guard (by assumption)).2
    | exact absurd (by assumption) four
    | exact absurd (by assumption) nine
    | exact absurd (by assumption) thirteen
    | exact absurd (by assumption) fourteen
    | exact absurd (by assumption) seven
    | exact absurd (by assumption) twelve
    | exact absurd (by assumption) eight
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
         | exact jumpJoined
         | exact jumpResumed (other _ (by assumption) (by decide))
         | exact jumpEnter (other _ (by assumption) (by decide))
         | exact jumpGive (by assumption) (by assumption)
         | exact jumpBreak (by assumption) (by assumption)
         | exact jumpContinue (by assumption) (by assumption) fun _ eq => (ite_eq_left (by assumption)).trans eq
         | exact jumpContinue (by assumption) (by assumption) fun _ eq => (ite_eq_right (by assumption)).trans eq
         | exact toTwelve (by assumption) (.inl (by assumption))
         | exact toTwelve (by assumption) (.inr (by assumption)))
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       refine of_callRow (callOf_fn (by assumption)) fun _ eq => ?_
       first
         | exact some_to eq (own (other _ (by assumption) (by decide)) (by decide))
         | exact map_to eq (resumed (other _ (by assumption) (by decide)))
         | exact map_to eq fun _ _ => own (other _ (by assumption) (by decide)) (ph := 3) (by decide)
         | exact map_to eq fun _ h =>
             goes (continues (other _ (by assumption) (by decide)) (given (by assumption) (by assumption) h)))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       refine of_targetRow (by first
         | exact instance_supplies texts (by assumption)
         | exact bound_supplies texts (by assumption)) fun _ eq => ?_
       first
         | exact some_to eq (own (other _ (by assumption) (by decide)) (by decide))
         | exact map_to eq (resumed (other _ (by assumption) (by decide)))
         | exact map_to eq fun _ h =>
             goes (continues (other _ (by assumption) (by decide)) (given (by assumption) (by assumption) h)))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact of_targetUpdateRow (update_supplies texts (by assumption)) fun _ eq =>
         map_to eq (resumed (other _ (by assumption) (by decide))))
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       refine AtomicInside.of_startTargetRow fun _ _ _ _ kind eq => leads_entering rfl trivial rfl ?_
         (supplied_shut (instance_supplies texts (by assumption)) kind)
       first
         | exact map_to eq (resumed (other _ (by assumption) (by decide)))
         | exact map_to eq fun _ h => goes (after h))
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => leads_none rfl trivial fun _ mem => by
         obtain rfl := List.mem_singleton.1 mem
         exact entry_shut (ps := (entryWith f).2) selfFound rfl)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact of_updateRow (updateOf_fn (by assumption)) fun _ eq => map_to eq (resumed (other _ (by assumption) (by decide))))
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       first
         | exact of_apply (own (other _ (by assumption) (by decide)) (by decide))
         | exact of_apply (some_to (by assumption) (own (other _ (by assumption) (by decide)) (by decide)))
         | exact of_apply (map_to (by assumption) (resumed (other _ (by assumption) (by decide))))
         | exact of_apply (map_to (by assumption) fun _ h =>
             goes (continues (other _ (by assumption) (by decide)) (given (by assumption) (by assumption) h))))
    | (with_reducible refine .finish _ ?_
       first
         | exact begins (by assumption) (by assumption)
         | exact evaluates (by assumption)
         | exact shut rfl trivial rfl
         | exact joinSix (by assumption)
         | exact joins (other _ (by assumption) (by decide)) (by assumption) (by assumption)
         | exact joins (late 5 (by assumption) (by decide)) (by assumption) (by assumption)
         | exact joined (other _ (by assumption) (by decide)) (by assumption) (by assumption) (by assumption)
         | exact joinAll (by assumption) (other _ (by assumption) (by decide)) (by decide)
         | exact leads_one rfl trivial rfl (own (other _ (by assumption) (by decide)) (by decide))
         | exact leads_one rfl trivial rfl (chosen (other _ (by assumption) (by decide)) (by assumption))
         | exact leads_entering rfl trivial rfl (map_to (by assumption) (resumed (other _ (by assumption) (by decide))))
             (entry_shut (spawnOf_fn (by assumption)) (by first | assumption | rfl))
         | exact leads_entering rfl trivial rfl (map_to (by assumption) fun _ h => goes (after h))
             (entry_shut (spawnOf_fn (by assumption)) (by first | assumption | rfl)))
    | dsimp only
    | split

/-- The call of an atomic statement's guard, and the test of what it returned, keep the
statement open. -/
theorem guardRow_leads (texts : ReaderTexts prm src) (plain : p.caller = none)
    (at' : stmtAt f.body p.pos = some t) (carried : SourceStarts.Carries scope t.stmt pi.stmt)
    (prod : pi.stmt.prod = "atomic_stmt") (phase : p.phase = 2 ∨ p.phase = 3) :
    RowFinishes (Leads src f p) (stmtRow (fun q _ => q) prm src info p act f pi) := by
  have atomic : AtomicAt f.body p.pos := by
    unfold AtomicAt
    simp [prodAt, at', ← carried.prod, prod]
  have live : closedPhase p.phase = false := by rcases phase with h | h <;> rw [h] <;> rfl
  have returned : p.phase = 2 → To f p { p with phase := guardTestPhase } := by
    intro two
    refine ⟨rfl, plain, ⟨fun _ => .inr (.inr (.inl rfl)), fun h => ?_, fun h => ?_⟩, fun b o => ⟨live, ?_⟩⟩
    · have h : (3 : Nat) = 7 := h
      omega
    · have h : (3 : Nat) = 12 ∨ (3 : Nat) = 13 := h
      omega
    · rcases o.2 with around | ⟨same, _, atomic⟩
      · exact .inl around
      · exact .inr ⟨same, .inl two, atomic⟩
  have tested : p.phase = 3 → ∀ {entry : Arrival}, enterWith f.body p.pos 0 = some entry →
      To f p { fn := p.fn, pos := entry.1.1, phase := entry.1.2 } := by
    intro three entry h
    refine ⟨rfl, rfl, (enter_lands h).1.stage, fun b o => ⟨live, ?_⟩⟩
    rcases enter_open (stmtAt_length _ _ _ at') h o with around | ⟨same, atomic⟩
    · exact .inl around
    · exact .inr ⟨same, .inr (.inl three), atomic⟩
  rcases phase with h | h
  · have early : (leavePhase 0 ≤ 2) = False := eq_false (by decide)
    simp only [stmtRow, h, early, prod, ↓reduceIte]
    repeat' first
      | exact .outside _
      | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
         exact of_callRow (callOf_fn (by assumption)) fun _ eq => some_to eq (returned h))
      | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
         exact of_targetRow (instance_supplies texts (by assumption)) fun _ eq => some_to eq (returned h))
      | dsimp only
      | split
  · have early : (leavePhase 0 ≤ 3) = False := eq_false (by decide)
    simp only [stmtRow, h, early, prod, ↓reduceIte]
    repeat' first
      | exact .outside _
      | (apply RowFinishes.read; intro)
      | exact .finish _ (leads_one rfl trivial rfl (tested h (by assumption)))
      | dsimp only
      | split

/-- The rows at a completion, and after a completion on the way out. -/
theorem lateRow_leads (flat : Flat f.body) (fn : src.fn? p.fn = some f) (plain : p.caller = none)
    (at' : stmtAt f.body p.pos = some t) (carried : SourceStarts.Carries scope t.stmt pi.stmt)
    (stage : Stage f.body p.pos p.phase)
    (phase : p.phase = 4 ∨ p.phase = 9 ∨ p.phase = 13 ∨ p.phase = 14 ∨ p.phase = 7 ∨ p.phase = 12 ∨
      p.phase = 8) (next_ : pi.next = followingWith f.body p.pos) :
    RowFinishes (Leads src f p) (stmtRow (fun q _ => q) prm src info p act f pi) := by
  have name : f.name = p.fn := by simpa using List.find?_some fn
  have same : pi.stmt.prod = t.stmt.prod := carried.prod
  have here : prodAt f.body p.pos = some pi.stmt.prod := by simp [prodAt, at', same]
  -- A closed point of the statement.
  have closed : p.phase ≠ 7 ∧ p.phase ≠ 8 → ∀ {ph : Nat}, closedPhase ph = true → ph ≠ 13 → To f p { p with phase := ph } := by
    intro ne ph shut ne'
    refine ⟨rfl, plain, stage_own (fun atomic => ?_) ?_, fun b o => ?_⟩
    · have := stage.own atomic
      omega
    · refine ⟨?_, ?_, ne'⟩ <;> rintro rfl <;> cases shut
    · have no : closedPhase ph = false := o.1
      rw [shut] at no
      cases no
  have ended : p.phase = 4 ∨ p.phase = 9 ∨ p.phase = 14 ∨ p.phase = 13 → ∀ b, ¬ Open f.body b p.pos p.phase := by
    rintro (h | h | h | h) b o <;> (have no := o.1; rw [h] at no; cases no)
  have shut : ∀ {ctl : Control SourcePt}, ctl.continuations = [] → Passes ctl → entries ctl = [] → Leads src f p ctl :=
    fun on passes none_ => leads_none on passes fun _ mem => absurd (none_ ▸ mem) List.not_mem_nil
  have completes : ∀ {n : SourcePt}, n.fn = p.fn → n.caller = none → Stage f.body n.pos n.phase →
      (∀ b, ¬ Open f.body b n.pos n.phase) → (∃ b, Open f.body b p.pos p.phase) → Leads src f p (.atomicEnd n) := by
    intro n fn_ caller there none_ some_
    refine ⟨fun n' mem => ?_, fun _ _ => some_, fun n' eq => ?_, fun e mem => absurd mem List.not_mem_nil,
      fun _ _ _ eq => by cases eq⟩
    · obtain rfl := List.mem_singleton.1 mem
      exact ⟨fn_, caller, there, fun b o => absurd o (none_ b)⟩
    · rcases eq with eq | ⟨d, eq⟩ | ⟨ms, cs, eq⟩ <;> cases eq
  rcases phase with h | h | h | h | h | h | h
  · -- The values a return kept go to the caller.
    have early : (leavePhase 0 ≤ 4) = False := eq_false (by decide)
    simp only [stmtRow, h, early, ↓reduceIte]
    repeat' first
      | exact .outside _
      | exact .finish _ (shut rfl trivial rfl)
      | (apply RowFinishes.of_takeHeld; intro)
      | split
  · have early : (leavePhase 0 ≤ 9) = False := eq_false (by decide)
    simp only [stmtRow, h, early, ↓reduceIte]
    repeat' first
      | exact .outside _
      | exact .finish _ (shut rfl trivial rfl)
      | exact .finish _ (leads_one rfl trivial rfl (closed (by omega) rfl (by decide)))
      | (apply RowFinishes.of_takeHeld; intro)
      | split
  · -- After a completion on the way out.
    have early : (leavePhase 0 ≤ 13) = False := eq_false (by decide)
    have through : ∀ a, throughCompletion f.body p.pos 13 a = a := fun a => by simp [throughCompletion]
    obtain ⟨_, how⟩ := stage.leaves (.inr h)
    have back : ∀ {ph : Nat} {est own first}, ph = 14 ∨ ph = 9 → RowFinishes (Leads src f p)
        (edge (fun q _ => q) prm info f act p.pos 13 est (some ((p.pos, ph), [])) first own) := by
      intro ph est own first phases
      refine of_edge fun a eq => ?_
      cases eq
      rw [through]
      have to := closed (by omega) (ph := ph) (by rcases phases with rfl | rfl <;> rfl) (by omega)
      exact ⟨name, rfl, to.stage, to.back⟩
    have out : ∀ {a : Arrival}, wayOut f.body p.pos = some a → ∀ {est own first target}, target = some a →
        RowFinishes (Leads src f p) (edge (fun q _ => q) prm info f act p.pos 13 est target first own) := by
      intro a way est own first target eq
      subst eq
      refine of_edge fun a' eq => ?_
      cases eq
      rw [through]
      refine ⟨name, rfl, (wayOut_plain way).stage, fun b o => absurd o ?_⟩
      rcases how with prod | prod | ⟨t', way', leaves⟩
      · exfalso
        have prod : t.stmt.prod = "return_stmt" := by
          rw [here, same] at prod
          exact Option.some.inj prod
        simp [wayOut, at', prod] at way
      · exfalso
        have prod : t.stmt.prod = "let_stmt" := by
          rw [here, same] at prod
          exact Option.some.inj prod
        simp [wayOut, at', prod] at way
      · rw [way] at way'
        cases way'
        exact flat.out_shut way leaves
    by_cases ret : pi.stmt.prod = "return_stmt" ∨ pi.stmt.prod = "let_stmt"
    · have phases : (if startsWhole f.body then 14 else 9) = 14 ∨ (if startsWhole f.body then 14 else 9) = 9 := by
        split
        · exact .inl rfl
        · exact .inr rfl
      rcases ret with ret | ret <;>
        (simp only [stmtRow, h, early, ret, ↓reduceIte]
         exact back phases)
    · obtain ⟨t', way, leaves⟩ : ∃ t', wayOut f.body p.pos = some t' ∧ leavesAtomic f.body p.pos t'.1.1 t'.1.2 = true := by
        rcases how with prod | prod | way
        · rw [here] at prod
          exact absurd (.inl (Option.some.inj prod)) ret
        · rw [here] at prod
          exact absurd (.inr (Option.some.inj prod)) ret
        · exact way
      have way0 := way
      unfold wayOut at way
      simp only [at', Option.bind_some] at way
      split at way
      · rename_i prod
        have prod' : pi.stmt.prod = "break_stmt" := same.trans prod
        rw [← OwedRows.still carried (by simp [rowExprs, prod])] at way
        obtain ⟨q, loop, next⟩ := Option.bind_eq_some_iff.1 way
        simp only [stmtRow, h, early, prod', loop, ↓reduceIte]
        exact out way0 next
      · split at way
        · rename_i prod
          have prod' : pi.stmt.prod = "continue_stmt" := same.trans prod
          rw [← OwedRows.still carried (by simp [rowExprs, prod])] at way
          obtain ⟨q, loop, next⟩ := Option.bind_eq_some_iff.1 way
          simp only [stmtRow, h, early, prod', loop, ↓reduceIte]
          split
          · rename_i counted
            rw [ite_eq_left counted] at next
            exact out way0 next
          · rename_i other
            rw [ite_eq_right other] at next
            exact out way0 next
        · split at way
          · rename_i prod
            have prod' : pi.stmt.prod = "give_stmt" := same.trans prod
            obtain ⟨⟨q, x⟩, init, next⟩ := Option.bind_eq_some_iff.1 way
            simp only [stmtRow, h, early, prod', init, ↓reduceIte]
            repeat' first
              | exact .outside _
              | exact out way0 next
              | (rename_i eq _ _
                 cases eq
                 exact out way0 next)
              | (rename_i eq _
                 cases eq
                 exact out way0 next)
              | contradiction
              | split
          · cases way
  · have early : (leavePhase 0 ≤ 14) = False := eq_false (by decide)
    simp only [stmtRow, h, early, ↓reduceIte]
    split
    · refine .finish _ (leads_wait rfl rfl (fun _ eq => by cases eq) (fun _ _ _ eq => by cases eq)
        (closed (by omega) rfl (by decide)) fun b o => ?_)
      exact absurd o (ended (.inr (.inr (.inl h))) b)
    · exact .outside _
  · -- The end of the block.
    have early : (leavePhase 0 ≤ 7) = False := eq_false (by decide)
    have atomic := stage.ends h
    simp only [stmtRow, h, early, ↓reduceIte]
    refine .finish _ (completes rfl plain ⟨fun _ => .inr (.inr (.inr (.inr rfl))), fun eq => ?_, fun eq => ?_⟩ (fun b o => ?_)
      ⟨p.pos, by rw [h]; rfl, .inr ⟨rfl, .inr (.inr h), atomic⟩⟩)
    · have eq : (8 : Nat) = 7 := eq
      omega
    · have eq : (8 : Nat) = 12 ∨ (8 : Nat) = 13 := eq
      omega
    · have around : Around f.body b p.pos := open_other o (by show (8 : Nat) ≠ 2 ∧ (8 : Nat) ≠ 3 ∧ (8 : Nat) ≠ 7; decide)
      exact flat b p.pos around.1 atomic around
  · -- A completion on the way out.
    have early : (leavePhase 0 ≤ 12) = False := eq_false (by decide)
    obtain ⟨⟨c, around⟩, how⟩ := stage.leaves (.inl h)
    simp only [stmtRow, h, early, ↓reduceIte]
    refine .finish _ (completes rfl plain ⟨fun atomic => ?_, fun eq => ?_, fun _ => ⟨⟨c, around⟩, how⟩⟩
      (fun b o => ?_) ⟨c, by rw [h]; rfl, .inl (around_of around)⟩)
    · have := stage.own atomic
      omega
    · have eq : (13 : Nat) = 7 := eq
      omega
    · have no : closedPhase 13 = false := o.1
      cases no
  · -- After the end of the block.
    have early : (leavePhase 0 ≤ 8) = False := eq_false (by decide)
    simp only [stmtRow, h, early, ↓reduceIte]
    refine of_edge fun a eq => ?_
    rw [next_] at eq
    obtain ⟨there, back⟩ := (aim_follow at' eq).through (ph := 8) rfl
    exact ⟨name, rfl, there, by rw [h]; exact back⟩

/-! ## The row at a point of the source -/

theorem of_listRow (texts : ReaderTexts prm src) {es : List Tree} {i : Nat} {second : Bool}
    (h : ∀ ph, ph ≠ 7 ∧ ph ≠ 12 ∧ ph ≠ 13 → To f p { p with phase := ph }) :
    RowFinishes (Leads src f p) (listRow (fun q _ => q) prm src p act pi es i second) := by
  have after : afterListed es.length i ≠ 7 ∧ afterListed es.length i ≠ 12 ∧ afterListed es.length i ≠ 13 := by
    unfold afterListed
    split <;> omega
  unfold listRow
  repeat' first
    | exact .outside _
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact of_callRow (callOf_fn (by assumption)) fun _ eq => some_to eq (h _ after))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       exact of_targetRow (instance_supplies texts (by assumption)) fun _ eq => some_to eq (h _ after))
    | exact AtomicInside.of_holdRow fun _ => leads_one rfl trivial rfl (h _ (by omega))
    | exact of_apply (h _ after)
    | exact .write _ _ _ (.finish _ (leads_one rfl trivial rfl (h _ after)))
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

/-- Each row of a source goes on at a point where an atomic statement is open only
from such a point of the statement, or by beginning it, and completes a statement
that is open to a point where none is. -/
theorem sourceRow_leads (texts : ReaderTexts prm src) (fn : src.fn? p.fn = some f) (plain : p.caller = none)
    (flat : Flat f.body) (stage : Stage f.body p.pos p.phase) :
    RowFinishes (Leads src f p) (sourceRowWith (fun q _ => q) prm src posInfo p act) := by
  cases at' : stmtAt f.body p.pos with
  | none =>
    have hi : posInfo f p.pos = none := by simp [posInfo, at']
    simp only [sourceRowWith, plain, fn, hi]
    exact .outside _
  | some t =>
    obtain ⟨pi, hi, stmt, next_⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = t.stmt ∧
        pi.next = followingWith f.body p.pos := by
      simp only [posInfo, at', Option.map_some]
      exact ⟨_, rfl, rfl, rfl⟩
    have here : prodAt f.body p.pos = some pi.stmt.prod := by simp [prodAt, at', stmt]
    have rows : ∀ (pt : SourcePt) (pi' : PosInfo), pt.fn = p.fn → pt.caller = none → pt.pos = p.pos →
        SourceStarts.Carries pi.scope t.stmt pi'.stmt → Stage f.body pt.pos pt.phase → pi'.next = pi.next →
        RowFinishes (Leads src f pt) (stmtRow (fun q _ => q) prm src posInfo pt act f pi') := by
      intro pt pi' fn' plain' pos' carried stage' next'
      by_cases late : pt.phase = 4 ∨ pt.phase = 9 ∨ pt.phase = 13 ∨ pt.phase = 14 ∨ pt.phase = 7 ∨ pt.phase = 12 ∨
          pt.phase = 8
      · exact lateRow_leads flat (by rw [fn']; exact fn) plain' (by rw [pos']; exact at') carried stage' late
          (by rw [next', next_, pos'])
      · simp only [not_or] at late
        by_cases guard : pi'.stmt.prod = "atomic_stmt" ∧ (pt.phase = 2 ∨ pt.phase = 3)
        · exact guardRow_leads texts plain' (by rw [pos']; exact at') carried guard.1 guard.2
        exact stmtRow_leads texts (by rw [fn']; exact fn) plain' (by rw [pos']; exact at') carried stage' (by rw [next', next_, pos'])
          late.1 late.2.1 late.2.2.1 late.2.2.2.1 late.2.2.2.2.1 late.2.2.2.2.2.1
          late.2.2.2.2.2.2 fun prod => ⟨fun h => guard ⟨prod, .inl h⟩, fun h => guard ⟨prod, .inr h⟩⟩
    cases list : listStage? prm src p.fn pi.stmt p.phase with
    | some found =>
      obtain ⟨es, i, second⟩ := found
      simp only [sourceRowWith, plain, fn, hi, list]
      obtain ⟨prod, phases⟩ := listStage_return list
      have no : ¬ AtomicAt f.body p.pos := by
        intro atomic
        unfold AtomicAt at atomic
        rw [here, prod] at atomic
        exact absurd (Option.some.inj atomic) (by decide)
      have live : closedPhase p.phase = false := by
        simp only [closedPhase, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
      exact of_listRow texts fun ph ne => ⟨rfl, plain, stage_own no ne, fun _ o => ⟨live, .inl (open_apart o no)⟩⟩
    | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, fn, hi, list, moves]
        exact rows p pi rfl plain rfl (.inl stmt) stage rfl
      | some m =>
        have no : ¬ AtomicAt f.body p.pos := by
          intro atomic
          unfold AtomicAt at atomic
          rw [here] at atomic
          rw [Opening.whole_atomic (Option.some.inj atomic)] at moves
          cases moves
        have carried : SourceStarts.Carries pi.scope t.stmt m.stmt := .inr ⟨m, stmt ▸ moves, rfl⟩
        by_cases zero : p.phase = 0
        · simp only [sourceRowWith, plain, fn, hi, list, moves, ite_eq_left zero]
          refine AtomicInside.of_holdRow fun _ => leads_one rfl trivial rfl ⟨rfl, plain, stage_own no (ph := 11) (by decide),
            fun b o => ⟨by rw [zero]; rfl, .inl (open_apart o no)⟩⟩
        · by_cases second : p.phase = afterPartMove
          · have row := rows { p with phase := 0 } { pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope } rfl
              plain rfl carried (stage_own no (ph := 0) (by decide)) rfl
            simp only [sourceRowWith, plain, fn, hi, list, moves, ite_eq_right zero, ite_eq_left second]
            have row := row.mono (Q' := Leads src f p) fun ctl h => by
              have back : ∀ b, Open f.body b p.pos 0 → Open f.body b p.pos p.phase := fun b o =>
                ⟨by rw [second]; rfl, .inl (open_apart o no)⟩
              have forth : ∀ b, Open f.body b p.pos p.phase → Open f.body b p.pos 0 := fun b o =>
                ⟨rfl, .inl (open_apart o no)⟩
              refine ⟨fun n mem => ?_, fun n eq => (h.ends n eq).imp back, fun n eq b o => h.waits n eq b (forth b o),
                h.begins, fun o hd n eq => absurd (h.first o hd n eq).2 no⟩
              obtain ⟨name, called, there, opens⟩ := h.goes n mem
              refine ⟨name, called, there, fun b o => ?_⟩
              rcases opens b o with ⟨o, other⟩ | ⟨same, _, atomic, _⟩
              · exact .inl ⟨back b o, other⟩
              · have same : p.pos = b := same
                rw [← same] at atomic
                exact absurd atomic no
            simpa only [plain] using row
          · have row := rows p { pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope } rfl plain rfl carried
              stage rfl
            simp only [sourceRowWith, plain, fn, hi, list, moves, ite_eq_right zero, ite_eq_right second]
            have whole : p = { fn := p.fn, pos := p.pos, phase := p.phase } := by
              obtain ⟨_, _, _, caller⟩ := p
              cases (plain : caller = none)
              rfl
            rw [← whole]
            exact row

end Kernel.DescribeProof.AtomicPoints
