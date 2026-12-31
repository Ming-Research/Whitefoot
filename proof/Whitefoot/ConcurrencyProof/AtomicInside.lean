module

public import Whitefoot.ConcurrencyProof.OwedRows
public import Whitefoot.ConcurrencyProof.RunChains

/-!
# The rows inside the block of an atomic statement

A point stands inside the block of the atomic statement at `c` where its statement
is in that block or it is a later phase of the statement itself (`Inside`). A walk
comes to such a point only from inside the block (`walk_inside`), so each row of a
source goes on inside the block only from inside it, or by beginning the statement
at `c` (`sourceRow_follows`). No activation begins inside one. The same step over
the rows gives how they come to the statements of a run (`RunChains.Near`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the construct table's rows.
-/

@[expose] public section


namespace Kernel.AtomicInside

open DescribeProof.Formed OwedJoins OwedRows RunChains

variable {body : List Tree} {c pos : SPos} {t : Tree}

/-- The point is in the block of the statement at `c`, or completes it or follows its
completion. -/
def Inside (c : SPos) (p : SPos × Nat) : Prop :=
  (c ++ [0]) <+: p.1 ∨ (p.1 = c ∧ (p.2 = 7 ∨ p.2 = 8))

/-- A point at an atomic statement has one of that statement's phases. -/
def Fit (body : List Tree) (p : SPos × Nat) : Prop :=
  prodAt body p.1 = some "atomic_stmt" → p.2 = 0 ∨ p.2 = 7 ∨ p.2 = 8 ∨ p.2 = 11

theorem atomic_odd (atomic : prodAt body c = some "atomic_stmt") : c.length % 2 = 1 := by
  unfold prodAt at atomic
  cases eq : stmtAt body c with
  | none => simp [eq] at atomic
  | some s => exact stmtAt_length c body s eq

/-- A statement of a block is inside an atomic statement only with the block. -/
theorem inside_snoc {b : SPos} {j ph : Nat} (atomic : prodAt body c = some "atomic_stmt") (even : b.length % 2 = 0)
    (plain : ph ≠ 7 ∧ ph ≠ 8) (h : Inside c (b ++ [j], ph)) : (c ++ [0]) <+: b := by
  have odd := atomic_odd atomic
  rcases h with under | ⟨_, phase⟩
  · have under : (c ++ [0]) <+: b ++ [j] := under
    have le := under.length_le
    refine List.prefix_of_prefix_length_le under (List.prefix_append b [j]) ?_
    simp only [List.length_append, List.length_singleton] at le ⊢
    omega
  · have phase : ph = 7 ∨ ph = 8 := phase
    omega

/-- A walk resumed in a block arrives inside an atomic statement only where the
block is inside it. -/
theorem walk_inside (atomic : prodAt body c = some "atomic_stmt") : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat)
    (a : Arrival), b.length % 2 = 0 → resumeCore body fuel here b i = some a → Inside c a.1 → (c ++ [0]) <+: b := by
  intro fuel
  induction fuel with
  | zero => intro here b i a _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a even h inside
    cases block : blockAt body b with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rcases resume_step block h with ⟨j, p, ph⟩ | ⟨_, k, split, rest⟩
      · have at_ : a.1 = (b ++ [j], a.1.2) := by rw [← p]
        rw [at_] at inside
        exact inside_snoc atomic even (by omega) inside
      · have own : ∀ {ph}, a.1 = (b.dropLast, ph) → ph ≠ 7 ∧ ph ≠ 8 → (c ++ [0]) <+: b := by
          intro ph at_ plain
          rw [at_] at inside
          rcases inside with under | ⟨_, phase⟩
          · exact List.IsPrefix.trans under (List.dropLast_prefix b)
          · have phase : ph = 7 ∨ ph = 8 := phase
            omega
        rcases rest with ⟨_, at_⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, at_⟩ | ⟨prod, at_⟩ | ⟨_, r, inner, eq⟩
        · exact own at_ (by decide)
        · exact ih _ _ _ _ even inner (eq ▸ inside)
        · exact own at_ (by decide)
        · rw [at_] at inside
          rcases inside with under | ⟨same, _⟩
          · exact List.IsPrefix.trans under (List.dropLast_prefix b)
          · have same : b.dropLast = c := same
            have there : blockAt body (b.dropLast ++ [k]) = some ss := by
              rw [← split]
              exact block
            have zero : k = 0 := atomic_block there prod
            have whole : b = c ++ [0] := by rw [split, same, zero]
            exact ⟨[], by rw [List.append_nil, whole]⟩
        · have len := congrArg List.length split
          simp only [List.length_append, List.length_singleton] at len
          have up := ih _ _ _ _ (by simp only [List.length_dropLast]; omega) inner (eq ▸ inside)
          exact (up.trans (List.dropLast_prefix _)).trans (List.dropLast_prefix b)

/-- Where a walk arrives at an atomic statement, it begins the statement or completes it. -/
theorem walk_fit : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival), b.length % 2 = 0 →
    resumeCore body fuel here b i = some a → Fit body a.1 := by
  intro fuel
  induction fuel with
  | zero => intro here b i a _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a even h atomic
    cases block : blockAt body b with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rcases resume_step block h with ⟨j, p, ph⟩ | ⟨_, k, split, rest⟩
      · rcases ph with zero | five
        · exact .inl zero
        · exfalso
          rcases resume_lands _ _ _ _ _ even h with zero | ⟨_, t, r, at', start⟩ | ⟨later, _⟩
          · omega
          · have none_ : spawnBinding? t = none := not_start (by
              have : t.stmt.prod = "atomic_stmt" := by simpa [prodAt, at'] using atomic
              rw [this]
              decide)
            rw [none_] at start
            cases start
          · omega
      · rcases rest with ⟨prod, at_⟩ | ⟨_, _, r, inner, eq⟩ | ⟨prod, at_⟩ | ⟨_, at_⟩ | ⟨_, r, inner, eq⟩
        · have here : prodAt body a.1.1 = _ := (by rw [at_] : prodAt body a.1.1 = prodAt body b.dropLast).trans prod
          rw [here] at atomic
          simp at atomic
        · rw [← eq] at atomic ⊢
          exact ih _ _ _ _ even inner atomic
        · have here : prodAt body a.1.1 = _ := (by rw [at_] : prodAt body a.1.1 = prodAt body b.dropLast).trans prod
          rw [here] at atomic
          simp at atomic
        · exact .inr (.inl (by rw [at_]))
        · have len := congrArg List.length split
          simp only [List.length_append, List.length_singleton] at len
          rw [← eq] at atomic ⊢
          exact ih _ _ _ _ (by simp only [List.length_dropLast]; omega) inner atomic

/-! ## Where a row goes on -/

/-- The point `q` is inside no atomic statement that `p` is not inside, but for one
that is `begun` at `p`, and in a statement of a run or the body of a counted loop
only as `Near` and `Around` say. -/
structure Goes (body : List Tree) (begun : Prop) (p q : SPos × Nat) : Prop where
  inside : ∀ c, prodAt body c = some "atomic_stmt" → Inside c q → Inside c p ∨ begun ∧ p.1 = c
  fit : Fit body q
  near : Near body p q
  around : Around body p q

theorem goes_following {begun : Prop} {q : SPos} {ph : Nat} {a : Arrival} {s : Tree} (at' : stmtAt body q = some s)
    (under : q <+: pos) (h : followingWith body q = some a) : Goes body begun (pos, ph) a.1 :=
  ⟨fun _ atomic inside => .inl (.inl
      (((walk_inside atomic _ _ _ _ _ (statement_even at') h inside).trans (List.dropLast_prefix q)).trans under)),
    walk_fit _ _ _ _ _ (statement_even at') h, near_following at' under h, around_following at' under h⟩

theorem enter_even {q : SPos} {k : Nat} {s : Tree} (at' : stmtAt body q = some s) : (q ++ [k]).length % 2 = 0 := by
  have := stmtAt_length _ _ _ at'
  simp only [List.length_append, List.length_singleton]
  omega

theorem goes_entering {begun : Prop} {q : SPos} {k ph : Nat} {a : Arrival} {s : Tree} (at' : stmtAt body q = some s)
    (under : q <+: pos) (other : begun ∧ pos = q ∨ prodAt body q ≠ some "atomic_stmt")
    (test : prodAt body q = some "for_stmt" → pos = q ∧ (ph = 2 ∨ ph = leavePhase 0))
    (h : enterWith body q k = some a) : Goes body begun (pos, ph) a.1 := by
  refine ⟨fun c atomic inside => ?_, walk_fit _ _ _ _ _ (enter_even at') h, near_entering at' under h,
    around_entering at' under test h⟩
  have reach : (c ++ [0]) <+: q ++ [k] := walk_inside atomic _ _ _ _ _ (enter_even at') h inside
  by_cases long : (c ++ [0]).length ≤ q.length
  · exact .inl (.inl ((List.prefix_of_prefix_length_le reach (List.prefix_append q [k]) long).trans under))
  · have le := reach.length_le
    have whole := reach.eq_of_length (by
      simp only [List.length_append, List.length_singleton] at le long ⊢
      omega)
    have same : c = q := (List.append_inj' whole rfl).1
    subst same
    rcases other with ⟨began, same⟩ | other
    · exact .inr ⟨began, same⟩
    · exact absurd atomic other

/-- What is asked of the phase `ph'` that a row at `ph` goes on at in its statement:
it is a later one of the statement, or the statement is no call statement and, where
it is a counted loop, tested for its body at `ph` if `ph'` takes the edge into it. -/
abbrev Onto (body : List Tree) (pos : SPos) (ph ph' : Nat) : Prop :=
  Later ph' ∨ (prodAt body pos ≠ some "expr_stmt" ∧
    (prodAt body pos = some "for_stmt" → ph' = leavePhase 0 → ph = 2 ∨ ph = leavePhase 0))

/-- At a phase of its own a statement that is no atomic one stays where it was. -/
theorem goes_phase {begun : Prop} {ph ph' : Nat} (other : prodAt body pos ≠ some "atomic_stmt")
    (later : Onto body pos ph ph') : Goes body begun (pos, ph) (pos, ph') := by
  refine ⟨fun c atomic inside => ?_, fun atomic => absurd atomic other, near_own fun _ => later.imp id And.left,
    around_loop (List.prefix_refl pos) fun loop is => ⟨rfl, ?_⟩⟩
  rotate_left
  · rcases later with later | ⟨_, test⟩
    · exact absurd is later.2.2
    · exact test loop is
  rcases inside with under | ⟨same, _⟩
  · exact .inl (.inl under)
  · have same : pos = c := same
    rw [← same] at atomic
    exact absurd atomic other

theorem goes_loop {begun : Prop} {q : SPos} {ph ph' : Nat} (under : q <+: pos)
    (other : prodAt body q ≠ some "atomic_stmt") (later : Later ph') : Goes body begun (pos, ph) (q, ph') := by
  refine ⟨fun c atomic inside => ?_, fun atomic => absurd atomic other, near_loop under (.inl later),
    around_loop under fun _ is => absurd is later.2.2⟩
  rcases inside with inner | ⟨same, _⟩
  · exact .inl (.inl (List.IsPrefix.trans inner under))
  · have same : q = c := same
    rw [← same] at atomic
    exact absurd atomic other

/-- The join site of the starting call a binding statement binds, as `stmtRow` finds it. -/
def siteOf (body : List Tree) (pos : SPos) (s : Tree) : Option (String × List Nat × Option Nat) :=
  match spawnBinding? s, blockAt body pos.dropLast with
  | some (x, _), some ss =>
    some (x, joinsAt body pos.dropLast ss
      (siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x)),
      siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x))
  | _, _ => none

/-- The starting call of a statement is one of those joined at its site. -/
theorem site_joins {s : Tree} {x y : String} {ck ck' : List Tree} {chain : List Nat} {key : Option Nat}
    {ss : List Tree} (at' : stmtAt body pos = some t) (starts : spawnBinding? t = some (y, ck))
    (same : spawnBinding? s = some (y, ck'))
    (site : siteOf body pos s = some (x, chain, key)) (block : blockAt body pos.dropLast = some ss) :
    pos.getLast?.getD 0 ∈ joinsAt body pos.dropLast ss key := by
  unfold siteOf at site
  rw [block] at site
  split at site
  · rename_i start eq
    cases eq
    rw [same] at start
    cases start
    cases site
    obtain ⟨whole, even⟩ := snoc_of_statement at'
    rw [whole, stmtAt_snoc _ body _ even, block, Option.bind_some] at at'
    unfold joinsAt
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp at').1, ?_⟩
    simp only [List.head?_drop, at', starts, beq_self_eq_true]
  · cases site

/-- An entry is inside no atomic statement. -/
def Aside (src : Source) (e : SourcePt) : Prop :=
  ∀ f, src.fn? e.fn = some f → (∀ c, prodAt f.body c = some "atomic_stmt" → ¬ Inside c (e.pos, e.phase)) ∧
    Fit f.body (e.pos, e.phase)

/-- The entries a control names. -/
def entries {P : Type} : Control P → List P
  | .call e _ _ _ => [e]
  | .tail e _ _ => [e]
  | .start e _ _ _ _ => [e]
  | .overlap ms _ _ => ms.map (·.1)
  | _ => []

/-- The point `n` is one the row at `p` goes on at. -/
def Next (f : SourceFn) (p n : SourcePt) : Prop :=
  n.fn = p.fn ∧ n.caller = none ∧ Goes f.body False (p.pos, p.phase) (n.pos, n.phase)

/-- Where a row at `p` goes on with a control, and where what it begins starts. -/
def Follows (src : Source) (f : SourceFn) (p : SourcePt) (ctl : Control SourcePt) : Prop :=
  (∀ n ∈ ctl.continuations, n.fn = p.fn ∧ n.caller = none ∧
    Goes f.body (∃ o hd, ctl = .atomicBegin o hd n) (p.pos, p.phase) (n.pos, n.phase)) ∧
    ∀ e ∈ entries ctl, Aside src e

section Rows

variable {prm : RowParams} {src : Source} {info : PosLookup} {act : ActId} {scope : List (String × String)}
  {fuel : Nat} {p n : SourcePt} {f g : SourceFn} {s : Tree} {pi : PosInfo}

theorem Goes.weak {begun : Prop} {q r : SPos × Nat} (h : Goes body False q r) : Goes body begun q r :=
  ⟨fun c atomic inside => (h.inside c atomic inside).imp id fun h => h.1.elim, h.fit, h.near, h.around⟩

theorem follows_one {ctl : Control SourcePt} (on : ctl.continuations = [n]) (none_ : entries ctl = [])
    (h : Next f p n) : Follows src f p ctl := by
  refine ⟨fun n' mem => ?_, fun e mem => ?_⟩
  · rw [on, List.mem_singleton] at mem
    rw [mem]
    exact ⟨h.1, h.2.1, h.2.2.weak⟩
  · rw [none_] at mem
    cases mem

theorem follows_entering {ctl : Control SourcePt} {e : SourcePt} (on : ctl.continuations = [n])
    (one : entries ctl = [e]) (h : Next f p n) (aside : Aside src e) : Follows src f p ctl := by
  refine ⟨fun n' mem => ?_, fun e' mem => ?_⟩
  · rw [on, List.mem_singleton] at mem
    rw [mem]
    exact ⟨h.1, h.2.1, h.2.2.weak⟩
  · rw [one, List.mem_singleton] at mem
    rw [mem]
    exact aside

theorem follows_none {ctl : Control SourcePt} (on : ctl.continuations = []) (aside : ∀ e ∈ entries ctl, Aside src e) :
    Follows src f p ctl :=
  ⟨fun _ mem => absurd (on ▸ mem) List.not_mem_nil, aside⟩

/-- A function's first point is inside no atomic statement. -/
theorem entry_aside {e : SourcePt} {ps : List Passed} (found : src.fn? g.name = some g) (h : entryWith g = (e, ps)) :
    Aside src e := by
  have shape : e.fn = g.name ∧ e.phase = 0 ∧ (e.pos = [0] ∨ ∃ ph more, resumeAtWith g.body 8 [] 0 =
      some ((e.pos, ph), more)) := by
    unfold entryWith at h
    split at h
    · rename_i arr
      cases h
      exact ⟨rfl, rfl, .inr ⟨_, _, arr⟩⟩
    · cases h
      exact ⟨rfl, rfl, .inl rfl⟩
  obtain ⟨name, phase, at_⟩ := shape
  intro f' fn'
  rw [name, found] at fn'
  cases fn'
  refine ⟨fun c atomic inside => ?_, fun _ => .inl phase⟩
  rcases inside with under | ⟨_, later⟩
  · have under : (c ++ [0]) <+: e.pos := under
    rcases at_ with one | ⟨ph, more, arr⟩
    · have odd := atomic_odd atomic
      have le := under.length_le
      rw [one] at le
      simp only [List.length_append, List.length_singleton] at le
      omega
    · have le := (walk_inside atomic _ _ [] _ _ rfl arr (.inl under)).length_le
      simp at le
  · have later : e.phase = 7 ∨ e.phase = 8 := later
    omega

theorem supplied_aside {t : CallTarget} (supplies : Supplies src t) {e : SourcePt} (kind : t.kind = .supplied e) :
    Aside src e := by
  intro f' found
  rw [(supplies e kind).2.2] at found
  cases found

theorem map_next {A : Type} {q : A → SourcePt} {o : Option A} {r : SourcePt} (h : o.map q = some r)
    (hq : ∀ a, o = some a → Next f p (q a)) : Next f p r := by
  obtain ⟨a, eq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact hq a eq

theorem some_next {q r : SourcePt} (h : some q = some r) (hq : Next f p q) : Next f p r := by
  cases h
  exact hq

theorem of_callRow (found : src.fn? g.name = some g) {as : List (String × Tree)} {dests : List Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → Next f p r) :
    RowFinishes (Follows src f p) (callRow (fun q _ => q) prm src act scope fuel g as dests resume) :=
  callRow_ends_at fun _ _ _ r entry eq => follows_entering rfl rfl (hr r eq) (entry_aside found entry)

theorem of_updateRow {u : UpdateCall} (found : src.fn? u.fn.name = some u.fn) {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → Next f p r) :
    RowFinishes (Follows src f p) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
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
      have ends : ∀ args ps', RowFinishes (Follows src f p) (.finish (.call e args ps' r)) := fun _ _ =>
        .finish _ (follows_entering rfl rfl (hr r rfl) (entry_aside found entry))
      simp only [entry]
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _

theorem of_enterTarget {t : CallTarget} (supplies : Supplies src t) {hs : List Held} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → Next f p r) :
    RowFinishes (Follows src f p) (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine RowFinishes.of_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    have back := hr r rfl
    cases kind : t.kind with
    | supplied entry => exact .finish _ (follows_entering rfl rfl back (supplied_aside supplies kind))
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ (follows_one rfl rfl back)
        | exact .finish _ (follows_none rfl fun _ mem => absurd mem List.not_mem_nil)
        | split

theorem of_targetRow {t : CallTarget} (supplies : Supplies src t) {as : List Tree} {dest : Place}
    {resume : Option SourcePt} (hr : ∀ r, resume = some r → Next f p r) :
    RowFinishes (Follows src f p) (targetRow (fun q _ => q) prm src act scope fuel t as dest resume) :=
  RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr

theorem of_targetUpdateRow {u : TargetUpdate} (supplies : Supplies src u.target) {resume : Option SourcePt}
    (hr : ∀ r, resume = some r → Next f p r) :
    RowFinishes (Follows src f p) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr
  · exact .read _ _ fun _ => RowFinishes.of_withAtoms fun _ => of_enterTarget supplies hr

theorem of_startTargetRow {Q : Control SourcePt → Prop} {t : CallTarget} {as : List Tree} {dest : Option Place}
    {resume : Option SourcePt}
    (h : ∀ e args r walk, t.kind = .supplied e → resume = some r → Q (.start e args dest r walk)) :
    RowFinishes Q (startTargetRow (fun q _ => q) prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine RowFinishes.of_withAtoms fun hs => RowFinishes.of_withPassed fun args => ?_
  split
  · exact .outside _
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _
      | some r => exact .finish _ (h _ _ _ _ kind rfl)
    | host fn writes ends => cases resume <;> exact .outside _

theorem of_apply {op : ObjectOp} {h : Held} {dest : Place} (hn : Next f p n) :
    RowFinishes (Follows src f p) (op.apply h dest n) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _
    | exact .finish _ (follows_one rfl rfl hn)
    | (apply RowFinishes.read; intro)
    | split

theorem of_edge {est own : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {pos : SPos} {ph : Nat}
    (h : ∀ a, target = some a → Next f p
      { fn := f.name, pos := (throughCompletion f.body pos ph a).1.1,
        phase := (throughCompletion f.body pos ph a).1.2 }) :
    RowFinishes (Follows src f p) (edge (fun q _ => q) prm info f act pos ph est target first own) := by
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
    · exact .finish _ (follows_one rfl rfl here)
    · exact .finish _ (follows_one rfl rfl here)

/-- Close that a phase a row goes on at is a later one of its statement, or that
the statement is no call statement. -/
local macro "later_phase " call:term : tactic => `(tactic|
  first
    | exact .inl (by decide)
    | exact .inr ⟨$call _ (by assumption) (by decide), fun _ is => absurd is (by decide)⟩
    | exact .inl (by split <;> decide))

set_option maxHeartbeats 8000000 in
/-- Each row of a statement goes on inside an atomic statement's block only from
inside it, or by beginning the statement. -/
theorem stmtRow_follows (texts : ReaderTexts prm src) (fn : src.fn? p.fn = some f) (plain : p.caller = none)
    (at' : stmtAt f.body p.pos = some t) (same : t.stmt.prod = pi.stmt.prod) (fit : Fit f.body (p.pos, p.phase))
    (next_ : pi.next = followingWith f.body p.pos)
    (binds : ∀ x ck, spawnBinding? t = some (x, ck) → ∃ ck', spawnBinding? pi.stmt = some (x, ck')) :
    RowFinishes (Follows src f p) (stmtRow (fun q _ => q) prm src info p act f pi) := by
  have name : f.name = p.fn := by simpa using List.find?_some fn
  have here : prodAt f.body p.pos = some pi.stmt.prod := by simp [prodAt, at', same]
  have other : ∀ k, pi.stmt.prod = k → k ≠ "atomic_stmt" → prodAt f.body p.pos ≠ some "atomic_stmt" := by
    intro k is ne eq
    rw [here, is] at eq
    exact ne (Option.some.inj eq)
  have late : ∀ k, p.phase = k → (k ≠ 0 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 11) → prodAt f.body p.pos ≠ some "atomic_stmt" := by
    intro k is ne eq
    have fit : p.phase = 0 ∨ p.phase = 7 ∨ p.phase = 8 ∨ p.phase = 11 := fit eq
    omega
  have call : ∀ k, pi.stmt.prod = k → k ≠ "expr_stmt" → prodAt f.body p.pos ≠ some "expr_stmt" := by
    intro k is ne eq
    rw [here, is] at eq
    exact ne (Option.some.inj eq)
  have own : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {ph : Nat},
      Onto f.body p.pos p.phase ph → Next f p { p with phase := ph } :=
    fun no _ later => ⟨rfl, plain, goes_phase no later⟩
  have eight : p.phase = 7 → Next f p { p with phase := 8 } := by
    intro seven
    refine ⟨rfl, plain, fun c atomic inside => .inl ?_, fun _ => .inr (.inr (.inl rfl)),
      near_own (ph' := 8) fun _ => .inl (by decide),
      around_loop (ph' := 8) (List.prefix_refl _) fun _ is => absurd is (by decide)⟩
    rcases inside with under | ⟨same, _⟩
    · exact .inl under
    · exact .inr ⟨same, .inl seven⟩
  have forth : ∀ k, pi.stmt.prod = k → k ≠ "for_stmt" → prodAt f.body p.pos ≠ some "for_stmt" := by
    intro k is ne eq
    rw [here, is] at eq
    exact ne (Option.some.inj eq)
  have after : ∀ {a}, pi.next = some a → Goes f.body False (p.pos, p.phase) a.1 := by
    intro a h
    rw [next_] at h
    exact goes_following at' List.prefix_rfl h
  have goes : ∀ {q : SPos × Nat}, Goes f.body False (p.pos, p.phase) q →
      Next f p { fn := p.fn, pos := q.1, phase := q.2 } := fun h => ⟨rfl, rfl, h⟩
  have continues : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {a}, Goes f.body False (p.pos, p.phase) a.1 →
      Goes f.body False (p.pos, p.phase) (stmtContinuation info f p.pos a).1 := by
    intro no a h
    unfold stmtContinuation
    split
    · exact h
    · exact goes_phase no (.inl (by decide))
  have resumed : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ a, pi.next = some a → Next f p
      { fn := p.fn, pos := (stmtContinuation info f p.pos a).1.1,
        phase := (stmtContinuation info f p.pos a).1.2 } := fun no a h => goes (continues no (after h))
  have around : ∀ {q : SPos}, q ∈ enclosing p.pos → q <+: p.pos := by
    intro q mem
    obtain ⟨r, _, shape, _⟩ := mem_enclosing mem
    exact ⟨r, shape.symm⟩
  have given : ∀ {q : SPos} {x : String}, enclosingInit f.body p.pos = some (q, x) →
      ∀ {a}, followingWith f.body q = some a → Goes f.body False (p.pos, p.phase) a.1 := by
    intro q x init a h
    obtain ⟨mem, u, _, atQ, _⟩ := enclosingInit_mem init
    exact goes_following atQ (around mem) h
  -- The edges.
  have edge_ : ∀ {est own first target}, prodAt f.body p.pos ≠ some "atomic_stmt" →
      (∀ a, target = some a → Goes f.body False (p.pos, p.phase) a.1) →
      RowFinishes (Follows src f p) (edge (fun q _ => q) prm info f act p.pos p.phase est target first own) := by
    intro est own first target no h
    refine of_edge fun a eq => ⟨name, rfl, ?_⟩
    unfold throughCompletion
    split
    · exact goes_phase (ph' := 12) no (.inl (by decide))
    · exact h a eq
  have jumpNext : ∀ {est own first},
      RowFinishes (Follows src f p) (edge (fun q _ => q) prm info f act p.pos p.phase est pi.next first own) := by
    intro est own first
    refine of_edge fun a eq => ⟨name, rfl, ?_⟩
    rw [DescribeProof.Formed.stays at' (.inl (next_.symm.trans eq))]
    exact after eq
  have jumpResumed : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {est own first}, RowFinishes (Follows src f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (pi.next.map (stmtContinuation info f p.pos)) first own) :=
    fun no => edge_ no fun a h => by
      obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 h
      exact continues no (after found)
  have tests : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {k a},
      (prodAt f.body p.pos = some "for_stmt" → k < 1 → p.phase = 2 ∨ p.phase = leavePhase 0) →
      testEdge f.body p.pos pi.stmt pi.next k = some a → Goes f.body False (p.pos, p.phase) a.1 := by
    intro no k a test h
    unfold testEdge at h
    split at h
    · rename_i lt
      refine goes_entering at' List.prefix_rfl (.inr no) (fun loop => ⟨rfl, test loop ?_⟩) h
      have loop : pi.stmt.prod = "for_stmt" := Option.some.inj (here.symm.trans loop)
      have one : (blocksOf pi.stmt).length ≤ 1 := by
        rw [for_blocks loop]
      omega
    · exact after h
  have jumpTest : 20 ≤ p.phase → ∀ {est own first}, RowFinishes (Follows src f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est
        (testEdge f.body p.pos pi.stmt pi.next (p.phase - leavePhase 0)) first own) :=
    fun later => edge_ (late _ rfl (by omega)) fun a h => tests (late _ rfl (by omega))
      (fun _ lt => .inr (by unfold leavePhase at lt ⊢; omega)) h
  have jumpEnter : prodAt f.body p.pos ≠ some "atomic_stmt" → prodAt f.body p.pos ≠ some "for_stmt" →
      ∀ {est own first k}, RowFinishes (Follows src f p)
      (edge (fun q _ => q) prm info f act p.pos p.phase est (enterWith f.body p.pos k) first own) :=
    fun no plain => edge_ no fun a h =>
      goes_entering at' List.prefix_rfl (.inr no) (fun loop => absurd loop plain) h
  have jumpOwn : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {est own first ph},
      Onto f.body p.pos p.phase ph → RowFinishes (Follows src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (some ((p.pos, ph), [])) first own) :=
    fun no _ _ _ _ later => edge_ no fun a h => by cases h; exact goes_phase no later
  have jumpGive : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {q x}, enclosingInit f.body p.pos = some (q, x) →
      ∀ {est own first}, RowFinishes (Follows src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (followingWith f.body q) first own) :=
    fun no _ _ init => edge_ no fun a h => given init h
  have looped : ∀ {q label}, enclosingLoop f.body p.pos label = some q →
      q <+: p.pos ∧ (∃ u, stmtAt f.body q = some u) ∧ prodAt f.body q ≠ some "atomic_stmt" := by
    intro q label loop
    obtain ⟨mem, u, atQ, kind⟩ := enclosingLoop_mem loop
    refine ⟨around mem, ⟨u, atQ⟩, fun eq => ?_⟩
    have eq : u.stmt.prod = "atomic_stmt" := by simpa [prodAt, atQ] using eq
    rcases kind with kind | kind <;> rw [eq] at kind <;> exact absurd kind (by decide)
  have jumpBreak : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {q label},
      enclosingLoop f.body p.pos label = some q → ∀ {est own first}, RowFinishes (Follows src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (followingWith f.body q) first own) := by
    intro no q label loop est own first
    obtain ⟨under, ⟨u, atQ⟩, _⟩ := looped loop
    exact edge_ no fun a h => goes_following atQ under h
  have jumpAgain : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {q label},
      enclosingLoop f.body p.pos label = some q → prodAt f.body q ≠ some "for_stmt" →
      ∀ {est own first}, RowFinishes (Follows src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (enterWith f.body q 0) first own) := by
    intro no q label loop endless est own first
    obtain ⟨under, ⟨u, atQ⟩, kind⟩ := looped loop
    exact edge_ no fun a h =>
      goes_entering atQ under (.inr kind) (fun loop => absurd loop endless) h
  have jumpUpdate : prodAt f.body p.pos ≠ some "atomic_stmt" → ∀ {q label},
      enclosingLoop f.body p.pos label = some q → ∀ {est own first}, RowFinishes (Follows src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (some ((q, 3), [])) first own) := by
    intro no q label loop est own first
    obtain ⟨under, _, kind⟩ := looped loop
    exact edge_ no fun a h => by cases h; exact goes_loop under kind (by decide)
  have even := statement_even at'
  have jumpJoined : p.phase = 6 → ∀ {x chain ss key est own first}, siteOf f.body p.pos pi.stmt = some (x, chain, key) →
      blockAt f.body p.pos.dropLast = some ss → RowFinishes (Follows src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (joinTarget f.body p.pos.dropLast ss key) first own) := by
    intro six x chain ss key est own first site block
    refine edge_ (late 6 six (by decide)) fun a h =>
      ⟨fun _ atomic inside => .inl (.inl ((walk_inside atomic _ _ _ _ _ even h inside).trans (List.dropLast_prefix _))),
        walk_fit _ _ _ _ _ even h, fun sits => ?_, around_walk even h (List.dropLast_prefix _)⟩
    obtain ⟨u, ⟨y, ck⟩, there, starts⟩ := sits six
    rw [at'] at there
    cases there
    obtain ⟨ck', same⟩ := binds y ck starts
    exact near_joined at' block (site_joins at' starts same site block) h (fun _ => ⟨t, _, at', starts⟩)
  have jumpJoinedAt : p.phase = 6 → ∀ {d : String × List Tree} {ss est own first}, spawnBinding? pi.stmt = some d →
      blockAt f.body p.pos.dropLast = some ss → RowFinishes (Follows src f p)
        (edge (fun q _ => q) prm info f act p.pos p.phase est (joinTarget f.body p.pos.dropLast ss
          (siteKey ss (joinSiteOf f.body p.pos.dropLast ss (p.pos.getLast?.getD 0) d.1))) first own) := by
    intro six d ss est own first start block
    refine jumpJoined six (x := d.1) (chain := joinsAt f.body p.pos.dropLast ss
      (siteKey ss (joinSiteOf f.body p.pos.dropLast ss (p.pos.getLast?.getD 0) d.1))) ?_ block
    unfold siteOf
    rw [start, block]
  have joined : ∀ {ss : List Tree} {d : String × List Tree}, spawnBinding? pi.stmt = some d →
      blockAt f.body p.pos.dropLast = some ss → ∀ {key a j more},
        (joinsAt f.body p.pos.dropLast ss key).dropWhile (· != p.pos.getLast?.getD 0) = a :: j :: more →
          Next f p { p with pos := p.pos.dropLast ++ [j], phase := 5 } := by
    intro ss d _ block key a j more chain
    have mem : j ∈ joinsAt f.body p.pos.dropLast ss key := by
      refine (List.dropWhile_sublist (fun i => i != p.pos.getLast?.getD 0)).subset ?_
      rw [chain]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨rfl, plain, fun c atomic inside => .inl (.inl
      ((inside_snoc (ph := 5) atomic even (by decide) inside).trans (List.dropLast_prefix _))), fun atomic => ?_, ?_,
      around_join (ph' := 5) even (by decide)⟩
    rotate_left
    · obtain ⟨u, y, ck, at'', start, _⟩ := mem_joinsAt mem
      refine near_join (fun e => ?_) (by rw [stmtAt_snoc _ _ _ even, block, Option.bind_some, at'']) start
      rw [e] at at'
      cases at'
    exfalso
    obtain ⟨u, y, ck, at'', start, _⟩ := mem_joinsAt mem
    have atomic : prodAt f.body (p.pos.dropLast ++ [j]) = some "atomic_stmt" := atomic
    rw [prodAt, stmtAt_snoc _ _ _ even, block, Option.bind_some, at'', Option.map_some, Option.some.injEq] at atomic
    rw [not_start (by rw [atomic]; decide)] at start
    cases start
  have joins : ∀ {x chain key}, siteOf f.body p.pos pi.stmt = some (x, chain, key) → ∀ {a j more},
      chain.dropWhile (· != p.pos.getLast?.getD 0) = a :: j :: more →
        Next f p { p with pos := p.pos.dropLast ++ [j], phase := 5 } := by
    intro x chain key site a j more eq
    unfold siteOf at site
    split at site
    · rename_i binds block
      cases site
      exact joined binds block eq
    · cases site
  have chosen : prodAt f.body p.pos ≠ some "atomic_stmt" → prodAt f.body p.pos ≠ some "expr_stmt" →
      (prodAt f.body p.pos = some "for_stmt" → p.phase = 2) →
      ∀ {est k q}, testTarget info f p.pos p.phase est pi.stmt k
      (testEdge f.body p.pos pi.stmt pi.next k) = some q → Next f p { fn := p.fn, pos := q.1.1, phase := q.1.2 } := by
    intro no plain test est k q h
    unfold testTarget at h
    obtain ⟨a, found, eq⟩ := Option.map_eq_some_iff.1 h
    dsimp only at eq
    split at eq
    · rw [← eq]
      refine goes ?_
      unfold throughCompletion
      split
      · exact goes_phase no (.inl (by decide))
      · exact tests no (fun loop _ => .inl (test loop)) found
    · rw [← eq]
      exact goes (q := (p.pos, leavePhase k)) (goes_phase no (.inr ⟨plain, fun loop _ => .inl (test loop)⟩))
  have begins : prodAt f.body p.pos ≠ some "for_stmt" →
      ∀ {o hd entry}, enterWith f.body p.pos 0 = some entry → Follows src f p
      (.atomicBegin o hd { fn := p.fn, pos := entry.1.1, phase := entry.1.2 }) := by
    intro plain o hd entry h
    refine ⟨fun n' mem => ?_, fun e mem => absurd mem List.not_mem_nil⟩
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨rfl, rfl, goes_entering at' List.prefix_rfl (.inl ⟨⟨o, hd, rfl⟩, rfl⟩)
      (fun loop => absurd loop plain) h⟩
  have selfFound : src.fn? f.name = some f := by rw [name]; exact fn
  clear edge_ tests fit here
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun later => jumpTest later) (fun _ => ?_)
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
         | exact jumpJoined (by assumption) (by assumption) (by assumption)
         | exact jumpJoinedAt (by assumption) (by assumption) (by assumption)
         | exact jumpResumed (other _ (by assumption) (by decide))
         | exact jumpEnter (other _ (by assumption) (by decide)) (forth _ (by assumption) (by decide))
         | exact jumpGive (other _ (by assumption) (by decide)) (by assumption)
         | exact jumpBreak (other _ (by assumption) (by decide)) (by assumption)
         | exact jumpAgain (other _ (by assumption) (by decide)) (by assumption) 
             (fun eq => absurd (beq_iff_eq.mpr eq) (by assumption))
         | exact jumpUpdate (other _ (by assumption) (by decide)) (by assumption)
         | exact jumpOwn (other _ (by assumption) (by decide)) (by later_phase call))
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       refine of_callRow (callOf_fn (by assumption)) fun _ eq => ?_
       first
         | exact some_next eq (own (other _ (by assumption) (by decide)) (by later_phase call))
         | exact map_next eq (resumed (other _ (by assumption) (by decide)))
         | exact map_next eq fun _ _ => own (other _ (by assumption) (by decide)) (ph := 3) (.inl (by decide))
         | exact map_next eq fun _ h =>
             goes (continues (other _ (by assumption) (by decide)) (given (by assumption) h)))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       refine of_targetRow (by first
         | exact instance_supplies texts (by assumption)
         | exact bound_supplies texts (by assumption)) fun _ eq => ?_
       first
         | exact some_next eq (own (other _ (by assumption) (by decide)) (by later_phase call))
         | exact map_next eq (resumed (other _ (by assumption) (by decide)))
         | exact map_next eq fun _ h =>
             goes (continues (other _ (by assumption) (by decide)) (given (by assumption) h)))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact of_targetUpdateRow (update_supplies texts (by assumption)) fun _ eq =>
         map_next eq (resumed (other _ (by assumption) (by decide))))
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       refine of_startTargetRow fun _ _ _ _ kind eq => follows_entering rfl rfl ?_
         (supplied_aside (instance_supplies texts (by assumption)) kind)
       first
         | exact map_next eq (resumed (other _ (by assumption) (by decide)))
         | exact map_next eq fun _ h => goes (after h))
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => follows_none rfl fun _ mem => by
         obtain rfl := List.mem_singleton.1 mem
         exact entry_aside (ps := (entryWith f).2) selfFound rfl)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact of_updateRow (updateOf_fn (by assumption)) fun _ eq =>
         map_next eq (resumed (other _ (by assumption) (by decide))))
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       first
         | exact of_apply (own (other _ (by assumption) (by decide)) (by later_phase call))
         | exact of_apply (some_next (by assumption) (own (other _ (by assumption) (by decide)) (by later_phase call)))
         | exact of_apply (map_next (by assumption) (resumed (other _ (by assumption) (by decide))))
         | exact of_apply (map_next (by assumption) fun _ h =>
             goes (continues (other _ (by assumption) (by decide)) (given (by assumption) h))))
    | (with_reducible refine .finish _ ?_
       first
         | exact begins (forth _ (by assumption) (by decide)) (by assumption)
         | exact follows_none rfl fun _ mem => absurd mem List.not_mem_nil
         | exact follows_one rfl rfl (eight (by assumption))
         | exact follows_one rfl rfl (joins (by assumption) (by assumption))
         | exact follows_one rfl rfl (joined (by assumption) (by assumption) (by assumption))
         | exact follows_one rfl rfl (own (late _ (by assumption) (by decide)) (by later_phase call))
         | exact follows_one rfl rfl (own (other _ (by assumption) (by decide)) (by later_phase call))
         | exact follows_one rfl rfl (chosen (other _ (by assumption) (by decide)) (call _ (by assumption) (by decide))
             (fun loop => absurd loop (forth _ (by assumption) (by decide))) (by assumption))
         | exact follows_one rfl rfl (chosen (other _ (by assumption) (by decide)) (call _ (by assumption) (by decide))
             (fun _ => by
               simp only [beq_iff_eq] at *
               omega) (by assumption))
         | exact follows_entering rfl rfl (map_next (by assumption) (resumed (other _ (by assumption) (by decide))))
             (entry_aside (spawnOf_fn (by assumption)) (by first | assumption | rfl))
         | exact follows_entering rfl rfl (map_next (by assumption) fun _ h => goes (after h))
             (entry_aside (spawnOf_fn (by assumption)) (by first | assumption | rfl)))
    | dsimp only
    | split

/-! ## The row at a point of the source -/

theorem Goes.again {begun : Prop} {q : SPos × Nat} (h : Goes body begun (pos, 0) q) :
    Goes body begun (pos, afterPartMove) q := by
  refine ⟨fun c atomic inside => ?_, h.fit, fun _ b n count C k lt under =>
    (h.near (fun no => nomatch no) b n count C k lt under).imp
      (fun low => ⟨low.1, fun _ _ later => absurd rfl later.2.1⟩) id, fun l loop => ?_⟩
  rotate_left
  · obtain ⟨inner, own⟩ := h.around l loop
    have never : ¬ ((0 : Nat) = 2 ∨ (0 : Nat) = leavePhase 0) := by decide
    exact ⟨fun low => (inner low).imp id fun test => absurd test.2 never,
      fun same phase => absurd (own same phase).2 never⟩
  rcases h.inside c atomic inside with (under | ⟨_, phase⟩) | began
  · exact .inl (.inl under)
  · have phase : 0 = 7 ∨ 0 = 8 := phase
    omega
  · exact .inr began

theorem of_holdRow {Q : Control SourcePt → Prop} {m : PartMove} {second : Nat}
    (h : ∀ rest, Q (.scopeExit [] rest { p with phase := second })) :
    RowFinishes Q (holdRow (fun q _ => q) prm src p act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ (h _)
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

theorem of_listRow (texts : ReaderTexts prm src) {es : List Tree} {i : Nat} {second : Bool}
    (h : ∀ ph, Next f p { p with phase := ph }) :
    RowFinishes (Follows src f p) (listRow (fun q _ => q) prm src p act pi es i second) := by
  unfold listRow
  repeat' first
    | exact .outside _
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact of_callRow (callOf_fn (by assumption)) fun _ eq => some_next eq (h _))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       exact of_targetRow (instance_supplies texts (by assumption)) fun _ eq => some_next eq (h _))
    | exact of_holdRow fun _ => follows_one rfl rfl (h _)
    | exact of_apply (h _)
    | exact .write _ _ _ (.finish _ (follows_one rfl rfl (h _)))
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

/-- The phase of the statement's own row at a point. -/
theorem second_fit (fit : Fit body (pos, p.phase)) :
    Fit body (pos, if p.phase = afterPartMove then 0 else p.phase) := by
  intro atomic
  show (if p.phase = afterPartMove then 0 else p.phase) = 0 ∨ _
  split
  · exact .inl rfl
  · exact fit atomic

/-- Each row of a source goes on inside an atomic statement's block only from inside
it, or by beginning the statement, and begins each activation outside of one. -/
theorem sourceRow_follows (texts : ReaderTexts prm src) (fn : src.fn? p.fn = some f) (plain : p.caller = none)
    (fit : Fit f.body (p.pos, p.phase)) :
    RowFinishes (Follows src f p) (sourceRowWith (fun q _ => q) prm src posInfo p act) := by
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
    have bound : ∀ {s : Tree}, SourceStarts.Carries pi.scope t.stmt s →
        ∀ x ck, spawnBinding? t = some (x, ck) → ∃ ck', spawnBinding? s = some (x, ck') := by
      intro s carried x ck start
      obtain ⟨a, y, b, c, ck', rfl, rfl, form, _, marked⟩ := carried_binding carried start
      exact ⟨ck', SourceStarts.letCall_binding form marked⟩
    cases stage : listStage? prm src p.fn pi.stmt p.phase with
    | some found =>
      obtain ⟨es, i, second⟩ := found
      simp only [sourceRowWith, plain, fn, hi, stage]
      obtain ⟨prod, _⟩ := listStage_return stage
      have none_ : ∀ k, k ≠ "return_stmt" → prodAt f.body p.pos ≠ some k := by
        intro k ne is
        have is : t.stmt.prod = k := by simpa [prodAt, at'] using is
        rw [stmt, is] at prod
        exact ne prod
      exact of_listRow texts fun ph => ⟨rfl, plain, goes_phase (none_ _ (by decide)) (.inr ⟨none_ _ (by decide),
        fun loop => absurd loop (none_ _ (by decide))⟩)⟩
    | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, fn, hi, stage, moves]
        exact stmtRow_follows texts fn plain at' (by rw [stmt]) fit next_ (bound (.inl stmt))
      | some m =>
        by_cases zero : p.phase = 0
        · simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_left zero]
          refine of_holdRow fun _ => follows_one rfl rfl ⟨rfl, plain, fun c atomic inside => ?_, fun _ =>
            .inr (.inr (.inr rfl)), near_own fun later => absurd zero later.1,
            around_loop (ph' := afterPartMove) (List.prefix_refl _) fun _ is => absurd is (by decide)⟩
          rcases inside with under | ⟨_, phase⟩
          · exact .inl (.inl under)
          · have phase : (11 : Nat) = 7 ∨ (11 : Nat) = 8 := phase
            omega
        · have carried : SourceStarts.Carries pi.scope pi.stmt m.stmt := .inr ⟨m, moves, rfl⟩
          have row : RowFinishes (Follows src f { p with phase := if p.phase = afterPartMove then 0 else p.phase })
              (stmtRow (fun q _ => q) prm src posInfo
                { p with phase := if p.phase = afterPartMove then 0 else p.phase } act f
                { pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope }) :=
            stmtRow_follows texts fn plain at' (by rw [← stmt]; exact carried.prod.symm) (second_fit fit) next_
              (bound (.inr ⟨m, by rw [← stmt]; exact moves, rfl⟩))
          simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_right zero]
          have row := row.mono (Q' := Follows src f p) fun ctl h => ⟨fun n mem => by
            obtain ⟨name, called, goes⟩ := h.1 n mem
            refine ⟨name, called, ?_⟩
            change Goes f.body _ (p.pos, if p.phase = afterPartMove then 0 else p.phase) _ at goes
            by_cases second : p.phase = afterPartMove
            · rw [ite_eq_left second] at goes
              rw [second]
              exact goes.again
            · rw [ite_eq_right second] at goes
              exact goes, h.2⟩
          simpa only [plain] using row

/-- Which way the row that comes to an atomic statement goes: it ends the owner of a
part the statement's handle is, or begins the statement at the first point of its block. -/
theorem atomicRow_begins (fn : src.fn? p.fn = some f) (plain : p.caller = none)
    (atomic : prodAt f.body p.pos = some "atomic_stmt") (phase : p.phase = 0 ∨ p.phase = afterPartMove) :
    RowFinishes (fun ctl => ∃ rest, ctl = .scopeExit [] rest { p with phase := afterPartMove })
        (sourceRowWith (fun q _ => q) prm src posInfo p act) ∨
      ∃ entry, RowFinishes (fun ctl => ∃ o hd, ctl = .atomicBegin o hd entry)
        (sourceRowWith (fun q _ => q) prm src posInfo p act) := by
  cases at' : stmtAt f.body p.pos with
  | none => simp [prodAt, at'] at atomic
  | some t =>
    have prod : t.stmt.prod = "atomic_stmt" := by simpa [prodAt, at'] using atomic
    obtain ⟨pi, hi, stmt⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = t.stmt := by
      simp only [posInfo, at', Option.map_some]
      exact ⟨_, rfl, rfl⟩
    have begins : ∀ (pt : SourcePt) (pi' : PosInfo), pt.pos = p.pos → pt.fn = p.fn → pi'.stmt.prod = "atomic_stmt" →
        (pt.phase = 0 ∨ pt.phase = 11) →
        ∃ entry, RowFinishes (fun ctl => ∃ o hd, ctl = .atomicBegin o hd entry)
          (stmtRow (fun q _ => q) prm src posInfo pt act f pi') := by
      intro pt pi' samePos sameFn kind phase
      have early0 : (leavePhase 0 ≤ 0) = False := eq_false (by decide)
      have early11 : (leavePhase 0 ≤ 11) = False := eq_false (by decide)
      cases entry : enterWith f.body pt.pos 0 with
      | none =>
        refine ⟨p, ?_⟩
        rcases phase with h | h <;>
          (simp only [stmtRow, early0, early11, h, kind, entry, ↓reduceIte]
           repeat' first
             | contradiction
             | exact .outside _
             | split)
      | some e =>
        refine ⟨{ fn := pt.fn, pos := e.1.1, phase := e.1.2 }, ?_⟩
        rcases phase with h | h <;>
          (simp only [stmtRow, early0, early11, h, kind, entry, ↓reduceIte]
           repeat' first
             | exact .outside _
             | (refine RowFinishes.of_withHandles ?_; intro)
             | apply RowFinishes.of_writeAll
             | (refine .finish _ ?_
                have eq := Option.some.inj (by assumption : some e = some _)
                subst eq
                exact ⟨_, _, rfl⟩)
             | (apply RowFinishes.of_withPlace; intro)
             | (apply RowFinishes.read; intro)
             | split)
    have stage : listStage? prm src p.fn pi.stmt p.phase = none := by
      simp [listStage?, stmt, prod]
    cases moves : partMove? pi.scope pi.stmt with
    | none =>
      simp only [sourceRowWith, plain, fn, hi, stage, moves]
      exact .inr (begins p pi rfl rfl (by rw [stmt]; exact prod) phase)
    | some m =>
      by_cases zero : p.phase = 0
      · simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_left zero]
        exact .inl (of_holdRow fun rest => ⟨rest, by simp only [plain]⟩)
      · have second : p.phase = afterPartMove := phase.resolve_left zero
        have carried : SourceStarts.Carries pi.scope pi.stmt m.stmt := .inr ⟨m, moves, rfl⟩
        have here := begins { p with phase := 0 } { pi with stmt := m.stmt, scope := m.names p.pos ++ pi.scope }
          rfl rfl (by
            show m.stmt.prod = _
            rw [carried.prod, stmt]
            exact prod) (.inl rfl)
        simp only [sourceRowWith, plain, fn, hi, stage, moves, ite_eq_right zero, ite_eq_left second]
        refine .inr ?_
        simpa only [plain] using here

end Rows

end Kernel.AtomicInside
