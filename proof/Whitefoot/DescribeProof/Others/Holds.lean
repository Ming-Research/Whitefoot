module

public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.DescribeProof.Forms.Came
public import Whitefoot.DescribeProof.Forms.Inside
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Others.LastBegan
public import Whitefoot.DescribeProof.Others.Stages
public import Whitefoot.OwnProofs.HostCalls

/-!
# The object a strand holds is the one its open statement began on (part L8, #2021)

A strand goes on at a point where an atomic statement is open in one activation at
most, and it holds the object that activation last began the statement on
(`Keeps`, `keeps`). A strand that waits at the statement holds none yet: the mode
names the object. A strand that waits for joins, members or its host inside the
statement holds it still.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.AtomicPoints

open CallProof Home Others Began
open AtomicInside (entries)

variable {src : Source} {K K' : ActId → SPos → List ObjId → Prop} {hold : List ObjId} {a : ActId} {p n : SourcePt}
  {T L : List (ActId × SourcePt)}

/-- An atomic statement is open at the point. -/
def OpenAt (src : Source) (b : SPos) (p : SourcePt) : Prop :=
  ∃ f, src.fn? p.fn = some f ∧ Open f.body b p.pos p.phase

/-- The point's phase says what `Stage` says of its statement. -/
def Staged (src : Source) (p : SourcePt) : Prop := ∀ f, src.fn? p.fn = some f → Stage f.body p.pos p.phase

theorem Shut.staged (h : Shut src p) : Staged src p := fun f found => (h f found).1

theorem Shut.away (h : Shut src p) (b : SPos) : ¬ OpenAt src b p := fun ⟨f, found, o⟩ => (h f found).2 b o

/-! ## The points a strand's activations go on at -/

/-- Among the points activations go on at, a statement is open at one at most, and
there `hold` is the list of objects `K` gives. -/
structure Tops (src : Source) (K : ActId → SPos → List ObjId → Prop) (hold : List ObjId) (T : List (ActId × SourcePt)) :
    Prop where
  staged : ∀ x ∈ T, Staged src x.2
  held : ∀ x ∈ T, ∀ b, OpenAt src b x.2 → K x.1 b hold ∧ hold ≠ []
  one : T.Pairwise fun x y => ∀ b c, OpenAt src b x.2 → ¬ OpenAt src c y.2

theorem Tops.nil : Tops src K hold [] :=
  ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), .nil⟩

theorem Tops.none_ (h : Tops src K [] T) : ∀ x ∈ T, ∀ b, ¬ OpenAt src b x.2 := by
  intro x mem b o
  exact (h.held x mem b o).2 rfl

theorem Tops.drop {x : ActId × SourcePt} (h : Tops src K hold (x :: T)) : Tops src K hold T :=
  ⟨fun y mem => h.staged y (List.mem_cons_of_mem _ mem), fun y mem => h.held y (List.mem_cons_of_mem _ mem),
    (List.pairwise_cons.1 h.one).2⟩

theorem Tops.mono (h : Tops src K hold T) (more : ∀ x ∈ T, ∀ b, OpenAt src b x.2 → ∀ o, K x.1 b o → K' x.1 b o) :
    Tops src K' hold T :=
  ⟨h.staged, fun x mem b o => (h.held x mem b o).imp_left (more x mem b o hold), h.one⟩

/-- Activations that begin come above the others. -/
theorem Tops.above (h : Tops src K hold T) (shut : ∀ x ∈ L, Shut src x.2) : Tops src K hold (L ++ T) := by
  refine ⟨fun x mem => ?_, fun x mem b o => ?_, List.pairwise_append.2 ⟨?_, h.one, fun x mem _ _ b _ o =>
    absurd o ((shut x mem).away b)⟩⟩
  · rcases List.mem_append.1 mem with mem | mem
    · exact (shut x mem).staged
    · exact h.staged x mem
  · rcases List.mem_append.1 mem with mem | mem
    · exact absurd o ((shut x mem).away b)
    · exact h.held x mem b o
  · clear h
    induction L with
    | nil => exact .nil
    | cons x L ih =>
      refine List.pairwise_cons.2 ⟨fun y _ b _ o => absurd o ((shut x List.mem_cons_self).away b), ih fun y mem =>
        shut y (List.mem_cons_of_mem _ mem)⟩

/-- The head goes on where no statement is open that was not. -/
theorem Tops.goes (h : Tops src K hold ((a, p) :: T)) (staged : Staged src n)
    (back : ∀ b, OpenAt src b n → OpenAt src b p) : Tops src K hold ((a, n) :: T) := by
  refine ⟨fun x mem => ?_, fun x mem b o => ?_, List.pairwise_cons.2 ⟨fun y mem b c o => ?_,
    (List.pairwise_cons.1 h.one).2⟩⟩
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact staged
    · exact h.staged x (List.mem_cons_of_mem _ mem)
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact h.held (a, p) List.mem_cons_self b (back b o)
    · exact h.held x (List.mem_cons_of_mem _ mem) b o
  · exact (List.pairwise_cons.1 h.one).1 y mem b c (back b o)

/-- The head begins a statement, where the strand held no object. -/
theorem Tops.begins {o : ObjId} {os : List ObjId} (h : Tops src K [] ((a, p) :: T)) (staged : Staged src n)
    (began : ∀ b, OpenAt src b n → K a b (o :: os)) : Tops src K (o :: os) ((a, n) :: T) := by
  have below : ∀ x ∈ T, ∀ b, ¬ OpenAt src b x.2 := fun x mem => h.none_ x (List.mem_cons_of_mem _ mem)
  refine ⟨fun x mem => ?_, fun x mem b o' => ?_, List.pairwise_cons.2 ⟨fun y mem _ c _ => below y mem c,
    (List.pairwise_cons.1 h.one).2⟩⟩
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact staged
    · exact h.staged x (List.mem_cons_of_mem _ mem)
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨began b o', List.cons_ne_nil _ _⟩
    · exact absurd o' (below x mem b)

/-- The head completes the statement that is open there. -/
theorem Tops.ends (h : Tops src K hold ((a, p) :: T)) (staged : Staged src n) (some_ : ∃ b, OpenAt src b p)
    (none_ : ∀ b, ¬ OpenAt src b n) : Tops src K [] ((a, n) :: T) := by
  obtain ⟨b, o⟩ := some_
  have below : ∀ x ∈ T, ∀ c, ¬ OpenAt src c x.2 := fun x mem c => (List.pairwise_cons.1 h.one).1 x mem b c o
  refine ⟨fun x mem => ?_, fun x mem c o' => ?_, List.pairwise_cons.2 ⟨fun y mem _ c _ => below y mem c,
    (List.pairwise_cons.1 h.one).2⟩⟩
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact staged
    · exact h.staged x (List.mem_cons_of_mem _ mem)
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact absurd o' (none_ c)
    · exact absurd o' (below x mem c)

/-! ## A strand -/

/-- The objects of the statement a strand is in or waits at. -/
def objects (md : Mode SourcePt) (hold : List ObjId) : List ObjId :=
  match md with
  | .atomic o h _ _ => h.held o
  | _ => hold

/-- A strand goes on where `Tops` says and holds no object while it waits at a
statement; it waits for anything else inside a statement only where it stays in it;
and an activation whose frame is on top in a statement executes a row next, or `J`
says that it executed its last row in the statement. -/
structure Keeps (src : Source) (K : ActId → SPos → List ObjId → Prop) (J : ActId → String → SPos → Prop) (live : Prop)
    (y : Strand SourcePt) : Prop where
  tops : Tops src K (objects y.mode y.holding) (targets y.mode y.frames)
  idle : header? y.mode ≠ none → y.holding = []
  stay : ∀ g rest n b, y.frames = g :: rest → next? y.mode = some n → OpenAt src b g.point →
    OpenAt src b n ∧ header? y.mode = none
  linked : ∀ g rest b, y.frames = g :: rest → OpenAt src b g.point →
    (live ∧ y.mode = .run ∧ y.pending = [] ∧ y.completed = false) ∨ J g.act g.point.fn b

variable {md md' : Mode SourcePt} {f : Frame SourcePt} {fs gs : List (Frame SourcePt)} {J : ActId → String → SPos → Prop}
  {live : Prop}

theorem keeps_running {y : Strand SourcePt} (mode : y.mode = .run) (h : Tops src K y.holding (targets .run y.frames))
    (linked : ∀ g rest b, y.frames = g :: rest → OpenAt src b g.point →
      (live ∧ y.pending = [] ∧ y.completed = false) ∨ J g.act g.point.fn b) : Keeps src K J live y := by
  refine ⟨?_, fun no => ?_, fun g rest n b _ next => ?_, fun g rest b eq o => (linked g rest b eq o).imp_left
    fun ⟨l, p, c⟩ => ⟨l, mode, p, c⟩⟩
  · rw [mode]
    exact h
  · rw [mode] at no
    exact absurd rfl no
  · rw [mode] at next
    cases next

theorem targets_run (f : Frame SourcePt) (fs : List (Frame SourcePt)) :
    targets .run (f :: fs) = (f.act, f.point) :: targets .run fs := by
  cases fs <;> rfl

theorem targets_append (gs fs : List (Frame SourcePt)) : targets .run (gs ++ fs) = targets .run gs ++ targets .run fs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.cons_append, targets_run, targets_run, ih, List.cons_append]

theorem targets_waits {n : SourcePt} (next : next? md = some n) (f : Frame SourcePt) (fs : List (Frame SourcePt)) :
    targets md (f :: fs) = (f.act, n) :: targets .run fs := by
  unfold targets
  rw [next]
  cases fs <;> rfl

/-! ## A row's control -/

/-- Where the controls of a frame's row lead. -/
structure Turns (src : Source) (p : SourcePt) (ctl : Control SourcePt) : Prop where
  name : ∀ n ∈ ctl.continuations, n.fn = p.fn
  goes : ∀ n ∈ ctl.continuations, Staged src n ∧ ∀ b, OpenAt src b n → (OpenAt src b p ∧ ∀ q, ctl ≠ .atomicEnd q) ∨
    (p.pos = b ∧ p.phase = 0 ∧ ∃ o hd, ctl = .atomicBegin o hd n)
  ends : ∀ n, ctl = .atomicEnd n → ∃ b, OpenAt src b p
  waits : ∀ n, (ctl = .join n ∨ (∃ d, ctl = .joinOne d n) ∨ ∃ ms cs, ctl = .overlap ms cs n) →
    ∀ b, OpenAt src b p → OpenAt src b n
  begins : ∀ e ∈ entries ctl, Shut src e
  first : ∀ o hd n, ctl = .atomicBegin o hd n → p.phase = 0 ∧ ∀ f, src.fn? p.fn = some f → AtomicAt f.body p.pos

theorem Leads.turns {fn : SourceFn} {ctl : Control SourcePt} (h : Leads src fn p ctl) (found : src.fn? p.fn = some fn) :
    Turns src p ctl := by
  have name : ∀ n ∈ ctl.continuations, src.fn? n.fn = some fn := fun n mem => by
    rw [(h.goes n mem).1]
    exact found
  refine ⟨fun n mem => (h.goes n mem).1, fun n mem => ⟨fun f there => ?_, ?_⟩, fun n eq => ?_, fun n eq => ?_, h.begins,
    fun o hd n eq => ⟨(h.first o hd n eq).1, fun f there => ?_⟩⟩
  · obtain rfl := Option.some.inj ((name n mem).symm.trans there)
    exact (h.goes n mem).2.2.1
  · rintro b ⟨f, there, o⟩
    obtain rfl := Option.some.inj ((name n mem).symm.trans there)
    rcases (h.goes n mem).2.2.2 b o with ⟨o, ne⟩ | ⟨pos, phase, _, begun⟩
    · exact .inl ⟨⟨_, found, o⟩, ne⟩
    · exact .inr ⟨pos, phase, begun⟩
  · obtain ⟨b, o⟩ := h.ends n eq
    exact ⟨b, fn, found, o⟩
  · rintro b ⟨f, there, o⟩
    obtain rfl := Option.some.inj (found.symm.trans there)
    have mem : n ∈ ctl.continuations := by
      rcases eq with rfl | ⟨d, rfl⟩ | ⟨ms, cs, rfl⟩ <;> exact List.mem_cons_self
    exact ⟨fn, name n mem, h.waits n eq b o⟩
  · obtain rfl := Option.some.inj (found.symm.trans there)
    exact (h.first o hd n eq).2

section Step

variable {env : Env} {m u : Machine SourcePt}

theorem control_keeps {st : Strand SourcePt} {ctl : Control SourcePt} {accs : List Access} {eff es : List Effect}
    (frames : st.frames = f :: fs) (run : st.mode = .run) (owes : st.pending = []) (going : st.completed = false)
    (alive : live) (tops : Tops src K st.holding ((f.act, f.point) :: targets .run fs))
    (here : ∀ b, OpenAt src b f.point → J f.act f.point.fn b) (turns : Turns src f.point ctl)
    (began : ∀ o hd q, ctl = .atomicBegin o hd q → f.point.phase = 0 → K f.act f.point.pos (hd.held o))
    (ok : applyControl env m st f fs ctl accs eff = .next u es) :
    ∀ t ∈ u.strands, t ∈ m.strands ∨ Keeps src K J live t := by
  have one : ∀ {X : Strand SourcePt}, u.strands = Strands.setL m.strands X → Keeps src K J live X →
      ∀ t ∈ u.strands, t ∈ m.strands ∨ Keeps src K J live t := by
    intro X e h t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr h
    · exact .inl old
  have back : ∀ {q}, q ∈ ctl.continuations → (∀ o hd n, ctl ≠ .atomicBegin o hd n) → ∀ b, OpenAt src b q →
      OpenAt src b f.point := fun mem ne b o =>
    ((turns.goes _ mem).2 b o).elim (·.1) fun ⟨_, _, o', hd, eq⟩ => absurd eq (ne o' hd _)
  have next : ∀ {q}, q ∈ ctl.continuations → (∀ o hd n, ctl ≠ .atomicBegin o hd n) → Tops src K st.holding
      ((f.act, q) :: targets .run fs) := fun mem ne => tops.goes (turns.goes _ mem).1 (back mem ne)
  have goes : ∀ {X : Strand SourcePt} {q kids}, q ∈ ctl.continuations → (∀ o hd n, ctl ≠ .atomicBegin o hd n) →
      X.mode = st.mode → X.holding = st.holding → X.frames = { f with point := q, children := kids } :: fs →
      Keeps src K J live X := by
    intro X q kids mem ne hm hh hf
    refine keeps_running (hm.trans run) ?_ fun g rest b eq o => .inr ?_
    · rw [hh, hf, targets_run]
      exact next mem ne
    · rw [hf] at eq
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      show J f.act q.fn b
      rw [turns.name q mem]
      exact here b (back mem ne b o)
  have enters : ∀ {X : Strand SourcePt} {q r : SourcePt} {kids}, q ∈ ctl.continuations →
      (∀ o hd n, ctl ≠ .atomicBegin o hd n) → next? X.mode = some q → header? X.mode = none →
      objects X.mode X.holding = st.holding → X.frames = { f with point := r, children := kids } :: fs →
      r.fn = f.point.fn → (∀ b, OpenAt src b r → OpenAt src b q) → Keeps src K J live X := by
    intro X q r kids mem ne to free same hf name stays
    refine ⟨?_, fun h => absurd free h, fun g rest n b eq to' o => ?_, fun g rest b eq o => .inr ?_⟩
    · rw [same, hf, targets_waits to]
      exact next mem ne
    · obtain rfl := Option.some.inj (to.symm.trans to')
      rw [hf] at eq
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨stays b o, free⟩
    · rw [hf] at eq
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      show J f.act r.fn b
      rw [name]
      exact here b (back mem ne b (stays b o))
  have born : ∀ {X : Strand SourcePt} {k : Frame SourcePt}, X.mode = .run → X.frames = [k] → k.point ∈ entries ctl →
      Keeps src K J live X := by
    intro X k hm hf mem
    refine keeps_running hm ?_ fun g rest b eq o => ?_
    · rw [hf, ← List.append_nil (targets .run [k])]
      refine Tops.nil.above fun x there => ?_
      obtain rfl := List.mem_singleton.1 there
      exact turns.begins _ mem
    · rw [hf] at eq
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact absurd o ((turns.begins _ mem).away b)
  cases ctl with
  | goto q => exact one (Strands.goto_strands ok) (goes List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl)
  | call entry args dests resume =>
    refine one (Strands.call_strands ok) (keeps_running run ?_ fun g rest b eq o => ?_)
    · show Tops src K st.holding (targets .run (_ :: _ :: fs))
      rw [targets_run, targets_run]
      exact Tops.above (L := [_]) (next List.mem_cons_self fun _ _ _ => nofun) fun x mem => by
        obtain rfl := List.mem_singleton.1 mem
        exact turns.begins entry List.mem_cons_self
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact absurd o ((turns.begins entry List.mem_cons_self).away b)
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨rfl, _, _, e⟩ | ⟨rfl, _, _, e⟩ | ⟨g, rest, rfl, e⟩
    · intro t ht
      rw [same] at ht
      exact .inl ht
    · exact one e (keeps_running run .nil fun _ _ _ eq => nomatch eq)
    · exact one e (keeps_running run .nil fun _ _ _ eq => nomatch eq)
    · exact one e (keeps_running run tops.drop fun _ _ _ _ _ => .inl ⟨alive, owes, going⟩)
  | tail entry args rel =>
    refine one (Strands.tail_strands ok) (keeps_running run ?_ fun g rest b eq o => ?_)
    · show Tops src K st.holding (targets .run (_ :: fs))
      rw [targets_run]
      exact Tops.above (L := [_]) tops.drop fun x mem => by
        obtain rfl := List.mem_singleton.1 mem
        exact turns.begins entry List.mem_cons_self
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact absurd o ((turns.begins entry List.mem_cons_self).away b)
  | start entry args dest q walk =>
    obtain ⟨S, e, _, hf, _, mode, _⟩ := Strands.start_strands ok
    intro t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr (goes List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl)
    · rcases List.mem_append.mp old with old | new
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp new
        exact .inr (born mode hf List.mem_cons_self)
  | join q =>
    exact one (Strands.join_strands ok) (enters List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl rfl rfl
      (turns.waits q (.inl rfl)))
  | joinOne dest q =>
    obtain ⟨_, _, _, _, _, e⟩ := Strands.joinOne_strands ok
    exact one e (enters List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl rfl rfl
      (turns.waits q (.inr (.inl ⟨dest, rfl⟩))))
  | overlap members cells q =>
    cases choice : env.overlap f.origin (m.counts f.origin).sites with
    | false =>
      have shut : ∀ k ∈ (inOrderMembers (m.setCounts f.origin
          { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
          f.origin (m.counts f.origin).sites 0 members).2, Shut src k.point := fun k there =>
        turns.begins _ (inOrder_points _ _ _ _ _ k there).1
      refine one (ReplaySteps.inOrder_strands choice ok) (keeps_running run ?_ fun g rest b eq o => ?_)
      · show Tops src K st.holding (targets .run (_ ++ _ :: fs))
        rw [targets_append, targets_run]
        refine Tops.above (next List.mem_cons_self fun _ _ _ => nofun) fun x mem => ?_
        obtain ⟨k, there, rfl⟩ := run_targets mem
        exact shut k there
      · have eq : (inOrderMembers (m.setCounts f.origin
            { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
            f.origin (m.counts f.origin).sites 0 members).2 ++ { f with point := q } :: fs = g :: rest := eq
        generalize (inOrderMembers _ _ _ _ _).2 = ks at eq shut
        cases ks with
        | nil =>
          obtain ⟨rfl, _⟩ := List.cons.inj eq
          refine .inr ?_
          show J f.act q.fn b
          rw [turns.name q List.mem_cons_self]
          exact here b (back List.mem_cons_self (fun _ _ _ => nofun) b o)
        | cons k ks =>
          obtain ⟨rfl, _⟩ := List.cons.inj eq
          exact absurd o ((shut _ List.mem_cons_self).away b)
    | true =>
      simp only [applyControl, choice, ↓reduceIte] at ok
      cases ok
      intro t ht
      rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
      · exact .inr (enters (r := f.point) (kids := f.children) List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl
          frames rfl (turns.waits q (.inr (.inr ⟨members, cells, rfl⟩))))
      · rcases members_born _ _ _ _ _ _ _ _ t old with old | ⟨mode, _, g, hf, _, mem, _⟩
        · exact .inl old
        · exact .inr (born mode hf mem)
  | create kind walk value dest q =>
    exact one (Strands.ctlCreate_strands ok) (goes List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl)
  | share o dest q =>
    exact one (Strands.ctlShare_strands ok) (goes List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl)
  | close handle dest q =>
    obtain ⟨_, _, _, e⟩ := ReplaySteps.close_strands ok
    exact one e (goes List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl)
  | scopeExit ends' rel q =>
    obtain ⟨_, e⟩ := Strands.scopeExit_strands ok
    exact one e (goes List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl)
  | atomicBegin target header q =>
    obtain ⟨none_, e⟩ := Strands.ctlAtomicBegin_strands ok
    have closed := tops
    rw [none_] at closed
    have shut : ∀ {g rest b}, st.frames = g :: rest → ¬ OpenAt src b g.point := by
      intro g rest b eq
      rw [frames] at eq
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact closed.none_ _ List.mem_cons_self b
    refine one e ⟨?_, fun _ => none_, fun g rest n b eq _ o => absurd o (shut eq), fun g rest b eq o =>
      absurd o (shut eq)⟩
    show Tops src K (header.held target) (targets (.atomic target header [] q) st.frames)
    rw [frames, targets_waits rfl]
    refine closed.begins (turns.goes q List.mem_cons_self).1 fun b o => ?_
    rcases (turns.goes q List.mem_cons_self).2 b o with ⟨o', _⟩ | ⟨rfl, zero, _⟩
    · exact absurd o' (closed.none_ _ List.mem_cons_self b)
    · exact began target header q rfl zero
  | atomicEnd q =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicEnd_strands ok
    have shut : ∀ b, ¬ OpenAt src b q := fun b o => by
      rcases (turns.goes q List.mem_cons_self).2 b o with ⟨_, ne⟩ | ⟨_, _, _, _, eq⟩
      · exact ne q rfl
      · cases eq
    refine one e (keeps_running run ?_ fun g rest b eq o => ?_)
    · show Tops src K [] (targets .run (_ :: fs))
      rw [targets_run]
      exact tops.ends (turns.goes q List.mem_cons_self).1 (turns.ends q rfl) shut
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact absurd o (shut b)
  | host fn args waits dest writes q =>
    cases waits with
    | false =>
      exact one (ReplaySteps.hostNow_strands rfl ok) (goes List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl)
    | true =>
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        intro t ht
        rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
        · exact .inr (enters (r := q) (kids := f.children) List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl rfl
            (turns.name q List.mem_cons_self) fun _ o => o)
        · rw [Machine.emit_strands, Strands.setCounts_strands] at old
          exact .inl old
  | input dest q =>
    exact one (ReplaySteps.input_strands ok) (goes List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl)
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      intro t ht
      rw [Strands.setCounts_strands, Machine.emit_strands] at ht
      exact .inl ht

variable {C : Type} [Code C SourcePt] {c : C} {s : StrandId}

/-- A step of a strand, `turns` saying where its row leads. -/
theorem strand_keeps {x : Strand SourcePt} {es : List Effect} (here : m.strand? s = some x) (alive : live)
    (old : Keeps src K J live x) (linked : ∀ g rest b, x.frames = g :: rest → OpenAt src b g.point →
      J g.act g.point.fn b)
    (turns : ∀ g, Ready m s g → ∀ ctl, Ends c g ctl → Turns src g.point ctl)
    (began : ∀ g store evs o hd q, Ready m s g →
      execRow x.reach (Code.rowAt c g.point g.act) m.store [] = .ok store evs (.atomicBegin o hd q) →
      g.point.phase = 0 → K g.act g.point.pos (hd.held o))
    (ok : stepStrand c env m s = .next u es) : ∀ t ∈ u.strands, t ∈ m.strands ∨ Keeps src K J live t := by
  obtain ⟨going, ⟨x', here', live_⟩, room⟩ := stepStrand_next_shape ok
  obtain rfl := Option.some.inj (here.symm.trans here')
  have running : m.ended = none := by
    cases e : m.ended with
    | none => rfl
    | some _ => rw [e] at going; cases going
  have one : ∀ {v : Machine SourcePt} {X : Strand SourcePt}, v.strands = Strands.setL m.strands X →
      Keeps src K J live X → ∀ t ∈ v.strands, t ∈ m.strands ∨ Keeps src K J live t := by
    intro v X e h t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr h
    · exact .inl old
  have set : ∀ {v : Machine SourcePt} {X : Strand SourcePt}, v.strands = m.strands → Keeps src K J live X →
      ∀ t ∈ (v.setStrand X).strands, t ∈ m.strands ∨ Keeps src K J live t := fun e h =>
    one (by rw [Strands.setStrand_strands, e]) h
  have leaves : ∀ {st : Strand SourcePt} {p : SourcePt}, st.frames = x.frames → st.mode = .run →
      st.holding = objects x.mode x.holding → st.pending = [] → st.completed = false → next? x.mode = some p →
      Keeps src K J live (st.goto p) := by
    intro st p hf hm hh hp hc hn
    have tops := old.tops
    unfold Strand.goto
    split
    · rename_i g rest e
      refine keeps_running hm ?_ fun _ _ _ _ _ => .inl ⟨alive, hp, hc⟩
      show Tops src K st.holding (targets .run (_ :: rest))
      rw [hh, targets_run]
      rw [← hf, e, targets_waits hn] at tops
      exact tops
    · rename_i e
      refine keeps_running hm ?_ fun _ _ _ _ _ => .inl ⟨alive, hp, hc⟩
      rw [e]
      exact .nil
  by_cases owes : x.pending = []
  · cases mode : x.mode with
    | run =>
      cases frames : x.frames with
      | nil =>
        unfold stepStrand at ok
        simp only [going, here, room, live_, owes, mode, Bool.false_eq_true, ↓reduceIte] at ok
        unfold rowStep at ok
        simp only [frames] at ok
        cases ok
      | cons f fs =>
        obtain ⟨store, evs, ctl, stamp, windows, row, ctl_⟩ := ReplaySteps.rowRawWith ok here owes mode frames
        have ready : Ready m s f := ⟨running, x, here, live_, owes, mode, fs, frames⟩
        have tops := old.tops
        rw [mode, frames, targets_run] at tops
        have all := control_keeps (st := { x with steps := x.steps + 1, windows }) frames mode owes live_ alive tops
          (fun b => linked f fs b frames) (turns f ready ctl ⟨_, _, _, _, row⟩) (fun o hd q eq zero => by
            rw [eq] at row
            exact began f store evs o hd q ready row zero) ctl_
        intro t ht
        rcases all t ht with same | keeps
        · refine .inl ?_
          have strands : (m.afterStampedRow x.id store evs stamp).strands = m.strands :=
            ReplaySteps.stamped_strands _ _ _ _ _
          rw [strands] at same
          exact same
        · exact .inr keeps
    | joining ids cells next =>
      exact one (ReplaySteps.joining_strands going here live_ room owes mode ok)
        (leaves rfl rfl (by rw [mode]; rfl) owes live_ (by rw [mode]; rfl))
    | host k dest writes next produced =>
      exact one (ReplaySteps.resume_strands going here live_ room owes mode ok)
        (leaves rfl rfl (by rw [mode]; rfl) owes live_ (by rw [mode]; rfl))
    | atomic o h seen next =>
      have none_ : x.holding = [] := old.idle (by rw [mode]; exact nofun)
      have tops := old.tops
      rw [mode] at tops
      have shut : ∀ {g rest b}, x.frames = g :: rest → ¬ OpenAt src b g.point := by
        intro g rest b eq o
        have no := (old.stay g rest next b eq (by rw [mode]; rfl) o).2
        rw [mode] at no
        cases no
      unfold stepStrand at ok
      simp only [going, here, room, live_, owes, mode, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [atomicStep] at ok
      have stays : ∀ {X : Strand SourcePt} seen', X.mode = .atomic o h seen' next → X.holding = x.holding →
          X.frames = x.frames → Keeps src K J live X := by
        intro X seen' hm hh hf
        refine ⟨?_, fun _ => hh.trans none_, fun g rest n b eq _ o => absurd o (shut (hf.symm.trans eq)),
          fun g rest b eq o => absurd o (shut (hf.symm.trans eq))⟩
        rw [hm, hf, targets_same (md := .atomic o h seen next) (md' := .atomic o h seen' next) rfl]
        exact tops
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok
           exact set (Machine.emit_strands _ _ _) (stays _ rfl rfl rfl))
        | (cases ok
           exact set rfl (stays _ rfl rfl rfl))
        | (cases ok
           exact set (Machine.emit_strands _ _ _) (leaves rfl rfl (by rw [mode]; rfl) rfl rfl (by rw [mode]; rfl)))
        | (cases ok
           exact set (Machine.emit_strands _ _ _)
             (leaves rfl rfl (by rw [mode]; rfl) owes live_ (by rw [mode]; rfl)))
  · cases p : x.pending with
    | nil => exact absurd p owes
    | cons job rest =>
      rw [stepStrand_pending going here live_ room p] at ok
      have same : ∀ {X : Strand SourcePt}, X.mode = x.mode → X.holding = x.holding → X.frames = x.frames →
          Keeps src K J live X := by
        intro X hm hh hf
        refine ⟨by rw [hm, hh, hf]; exact old.tops, by rw [hm, hh]; exact old.idle, by rw [hm, hf]; exact old.stay,
          fun g rest b eq o => .inr (linked g rest b (hf.symm.trans eq) o)⟩
      rcases ReplaySteps.pending_strands ok with ⟨_, _, _, e⟩ | ⟨_, _, e⟩
      · exact one e (same rfl rfl rfl)
      · exact one e (same rfl rfl rfl)

/-- The step that ends an execution keeps the strands. -/
theorem ending_strands {source : StepSource} (step : stepAt c env m source = some u) (running : m.ended = none)
    (ended : u.ended ≠ none) : u.strands = m.strands := by
  rcases endsOnlyByItsSource C SourcePt c env m u source step running ended with
    rfl | ⟨s, fs, ctl, rfl, ⟨st, f, store, evs, look, pending, mode, frames, exec⟩, how⟩
  · exact HeldLive.terminateStrands step
  · obtain ⟨stamp, windows, m₂, e, control, eq⟩ :=
      ReplaySteps.rowNextOfWith (show stepBy c env m s = some u from step) look pending mode frames exec
    rw [eq]
    show m₂.strands = m.strands
    refine Eq.trans ?_ (ReplaySteps.stamped_strands m st.id store evs stamp)
    rcases how with ⟨root, rfl, results, rfl⟩ | ⟨fn, args, status, dest, rfl⟩
    · have empty : st.id = [] := (ReplaySteps.foundId look).trans root
      rw [empty]
      simp only [applyControl, empty, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at control
      split at control
      · cases control
      · cases control
        rw [Machine.emit_strands]
    · simp only [applyControl] at control
      split at control
      · cases control
      · cases control
        rw [Strands.setCounts_strands, Machine.emit_strands]

end Step

/-! ## An execution -/

section Execution

/-- An activation is not at the first row of a statement that is open where it goes
on. -/
theorem open_away {m : Machine SourcePt} {z : Strand SourcePt} {x : ActId × SourcePt} {b : SPos} {S : Source}
    (nd : (z.frames.map (·.act)).Nodup) (found : m.strand? x.1.1 = some z) (mem : x ∈ targets z.mode z.frames)
    (o : OpenAt S b x.2) : ¬ AtBegin m x.1 b := by
  rintro ⟨k, ⟨_, z', found', _, _, mode, rest, frames⟩, act, pos, phase⟩
  obtain rfl := Option.some.inj (found.symm.trans found')
  rw [mode, frames, targets_run] at mem
  rw [frames, List.map_cons, List.nodup_cons] at nd
  have head : x = (k.act, k.point) := by
    rcases List.mem_cons.1 mem with eq | below
    · exact eq
    · obtain ⟨g, there, eq⟩ := run_targets below
      refine absurd ?_ nd.1
      rw [act, eq]
      exact List.mem_map.2 ⟨g, there, rfl⟩
  rw [head] at o
  obtain ⟨f, _, live, around | ⟨_, held, _⟩⟩ := o
  · exact around.2.2 pos.symm
  · rcases held with held | held | held <;> exact absurd (phase.symm.trans held) (by decide)

/-- Preparing a site changes no enclosing atomic statement. -/
private theorem preparation_turns {q : SourcePt} (name : q.fn = p.fn)
    (stage : Staged src q) (kept : ∀ b, OpenAt src b q → OpenAt src b p) :
    Turns src p (.goto q) where
  name n mem := by
    obtain rfl := List.mem_singleton.mp mem
    exact name
  goes n mem := by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨stage, fun b open_ => .inl ⟨kept b open_, by intro _ eq; cases eq⟩⟩
  ends _ eq := by cases eq
  waits := by rintro _ (eq | ⟨_, eq⟩ | ⟨_, _, eq⟩) <;> cases eq
  begins _ mem := nomatch mem
  first _ _ _ eq := by cases eq

private theorem header_turns (apart : ∀ f, src.fn? p.fn = some f → ¬ AtomicAt f.body p.pos) (phase : p.phase = 2)
    (fn : SourceFn) (act : ActId) :
    RowFinishes (Turns src p) (loopHeaderRow fn p act) := by
  have moves : ∀ q : SourcePt, q.fn = p.fn → q.pos = p.pos → q.phase ≠ 7 → q.phase ≠ 12 → q.phase ≠ 13 →
      Turns src p (.goto q) := by
    intro q name pos seven twelve thirteen
    refine preparation_turns name ?_ ?_
    · intro f found
      rw [name] at found
      rw [pos]
      exact ⟨fun atomic => absurd atomic (apart f found), fun eq => (seven eq).elim,
        fun eq => (eq.elim twelve thirteen).elim⟩
    · rintro b ⟨f, found, _, around | ⟨same, _, atomic⟩⟩
      · rw [name] at found
        rw [pos] at around
        exact ⟨f, found, by rw [phase]; rfl, .inl around⟩
      · rw [name] at found
        rw [same, pos] at atomic
        exact absurd atomic (apart f found)
  unfold loopHeaderRow
  split
  · exact .outside _
  · refine .read _ _ fun _ => .read _ _ fun _ => ?_
    split
    · split
      · refine readRefs_finishes _ ?_ _ _
        intro refs
        refine .finish _ ?_
        refine moves _ ?_ ?_ ?_ ?_ ?_
        · rfl
        · rfl
        all_goals change loopLaunchPhase ≠ _; decide
      · refine .finish _ ?_
        refine moves _ ?_ ?_ ?_ ?_ ?_
        · rfl
        · rfl
        all_goals change leavePhase 1 ≠ _; decide
    · exact .outside _

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- Where the controls of the row a strand executes next lead. -/
theorem ready_turns {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : RunsAt w permits src env entryStart received m)
    (covered : RunsCovered) {prior : List (Machine SourcePt)}
    (described : R.Described src env entryStart (m :: prior)) {s : StrandId} {g : Frame SourcePt} (ready : Ready m s g)
    (staged : Staged (R.source src) g.point) (ctl : Control SourcePt) (ends : Ends (R.code src) g ctl) :
    Turns (R.source src) g.point ctl := by
  obtain ⟨reach, before, after, evs, ran⟩ := ends
  have source := SiteCode.has_of_ran h.contexts.sites (ready_plain h ready) ran
  obtain ⟨strand, fn, s0, st0, inputs, H⟩ := FormsProof.here_of h covered described ready source
  rcases H.shape with row | ⟨_, prep⟩ | ⟨phase, row⟩
  · rw [row] at ran
    exact (own_execRow_finishes reach (sourceRow_leads h.rows.texts H.fn_ H.caller (not_nested h.accepts.contexts H.mem)
      (staged fn H.fn_)) ran).turns H.fn_
  · obtain ⟨refs, rfl⟩ := (prep _ _).1 _ _ _ ran
    exact preparation_turns rfl staged (fun _ open_ => open_)
  · rcases H.site_header h.static phase with loop | plain
    · rw [row] at ran
      refine own_execRow_finishes reach (header_turns (fun f found atomic => ?_) phase fn _) ran
      obtain rfl := Option.some.inj (found.symm.trans H.fn_)
      unfold AtomicAt Formed.prodAt at atomic
      rw [H.stands, Option.map_some, loop] at atomic
      exact absurd (Option.some.inj atomic) (by decide)
    · rw [plain] at ran
      exact (own_execRow_finishes reach (sourceRow_leads h.rows.texts H.fn_ H.caller
        (not_nested h.accepts.contexts H.mem) (staged fn H.fn_)) ran).turns H.fn_

theorem first_shut : Shut (R.source src) (R.source src).entryPt := by
  unfold Source.entryPt
  cases main : (R.source src).fn? "main" with
  | none =>
    intro f found
    rw [show (R.source src).fn? "main" = some f from found] at main
    cases main
  | some f =>
    have name : f.name = "main" := beq_iff_eq.1 (List.find?_some (p := fun g : SourceFn => g.name == "main") main)
    exact entry_shut (ps := (entryWith f).2) (by rw [name]; exact main) rfl

/-- The activation executed its last row in the machines `ms` in the statement at
the position. -/
def LeftOpen (src : Source) (ms : List (Machine SourcePt)) (a : ActId) (name : String) (b : SPos) : Prop :=
  ∃ n rest g, (n :: rest) <:+ ms ∧ Ready n a.1 g ∧ g.act = a ∧ g.point.fn = name ∧
    OpenAt src b g.point ∧
    ∀ n' rest', (n' :: rest') <:+ ms → rest.length < rest'.length → ∀ k, k.act = a → ¬ Ready n' a.1 k

theorem LeftOpen.now {S : Source} {ms : List (Machine SourcePt)} {m : Machine SourcePt} {a : ActId} {b : SPos}
    {g : Frame SourcePt} (ready : Ready m a.1 g) (act : g.act = a) (o : OpenAt S b g.point) :
    LeftOpen S (m :: ms) a g.point.fn b := by
  refine ⟨m, ms, g, List.suffix_refl _, ready, act, rfl, o, fun n' rest' sub longer => ?_⟩
  have := sub.length_le
  simp only [List.length_cons] at this
  omega

theorem LeftOpen.more {S : Source} {ms : List (Machine SourcePt)} {m : Machine SourcePt} {a : ActId} {b : SPos}
    {name : String} (h : LeftOpen S ms a name b) (none_ : ∀ k, k.act = a → ¬ Ready m a.1 k) :
    LeftOpen S (m :: ms) a name b := by
  obtain ⟨n, rest, g, sub, ready, act, named, o, later⟩ := h
  refine ⟨n, rest, g, sub.trans (List.suffix_cons _ _), ready, act, named, o, fun n' rest' sub' longer => ?_⟩
  rcases List.suffix_cons_iff.1 sub' with eq | shorter
  · cases eq
    exact none_
  · exact later n' rest' shorter longer

/-- What a strand of a described execution keeps. -/
theorem keeps {w : Witness R} {permits : HostPermits} (covered : RunsCovered) : ∀ (prior : List (Machine SourcePt))
    (m : Machine SourcePt), LandsAt w permits src env entryStart received m → DescribedSoFar (R := R) src env entryStart received m prior → ∀ y ∈ m.strands,
      Keeps (R.source src) (LastBegan (R.code src) prior) (LeftOpen (R.source src) prior) (m.ended = none) y := by
  intro prior
  induction prior with
  | nil =>
    intro m _ so y mem
    have start : m = Machine.start (R.started src entryStart received) := so.execution
    rw [start] at mem
    obtain rfl := List.mem_singleton.1 mem
    refine keeps_running rfl ?_ fun g rest b eq o => ?_
    · show Tops _ _ _ (targets .run [_])
      rw [← List.append_nil (targets .run [_])]
      refine Tops.nil.above fun x mem => ?_
      obtain rfl := List.mem_singleton.1 mem
      exact first_shut
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact absurd o (first_shut.away b)
  | cons m0 before ih =>
    intro m h so y mem
    have h0 := h.earlier so.execution (List.suffix_refl _)
    have so0 := soFar_before so (List.suffix_refl _)
    have described0 : R.Described src env entryStart (m0 :: before) := so.before _ (List.suffix_refl _)
    obtain ⟨⟨from_, step⟩, _⟩ := execution_tail so.execution
    have live0 := running_of_stepAt step
    have reach0 := h0.source
    have structs := FrameReach.struct_reaches h0.reaches
    have named : ∀ z ∈ m0.strands, ∀ k ∈ z.frames, m0.strand? k.act.1 = some z := fun z zmem k kmem =>
      strand_listed (R := w.realized src env entryStart received) (Realized.run_at.mp reach0.2.2.1) zmem (ExitHistory.frame_ids reach0 live0 zmem k kmem).symm
    -- An activation of the top frame of a strand in a statement was at its last row in it.
    have linked : ∀ z ∈ m0.strands, ∀ g rest b, z.frames = g :: rest → OpenAt (R.source src) b g.point →
        LeftOpen (R.source src) (m0 :: before) g.act g.point.fn b := by
      intro z zmem g rest b frames o
      have look := named z zmem g (by rw [frames]; exact List.mem_cons_self)
      by_cases ready : Ready m0 g.act.1 g
      · exact .now ready rfl o
      · have none_ : ∀ k, k.act = g.act → ¬ Ready m0 g.act.1 k := by
          intro k _ there
          refine ready ?_
          obtain ⟨live, z', look', going, owes, mode, rest', frames'⟩ := id there
          obtain rfl := Option.some.inj (look.symm.trans look')
          rw [frames] at frames'
          obtain ⟨rfl, _⟩ := List.cons.inj frames'
          exact there
        rcases (ih m0 h0.toLandsAt so0 z zmem).linked g rest b frames o with ⟨live, mode, owes, going⟩ | was
        · exact absurd ⟨live, z, look, going, owes, mode, rest, frames⟩ ready
        · exact was.more none_
    -- What was so of a strand is so with the machine it is of.
    have old : ∀ z ∈ m0.strands, Keeps (R.source src) (LastBegan (R.code src) (m0 :: before))
        (LeftOpen (R.source src) (m0 :: before)) (m.ended = none) z := by
      intro z zmem
      have was := ih m0 h0.toLandsAt so0 z zmem
      refine ⟨was.tops.mono fun x there b o _ began => began.more ?_, was.idle, was.stay, fun g rest b frames o =>
        .inr (linked z zmem g rest b frames o)⟩
      obtain ⟨k, kmem, kact⟩ := targets_frame there
      have look := named z zmem k kmem
      rw [kact] at look
      refine open_away (z := z) ?_ look there o
      have once := structs.once z zmem
      unfold FrameReach.owned at once
      have acts : (FrameReach.keys z).map (·.1) = z.frames.map (·.act) := by
        unfold FrameReach.keys FrameReach.key
        rw [List.map_map]
        rfl
      rw [acts] at once
      exact (List.nodup_append.1 once).1
    by_cases live : m.ended = none
    rotate_left
    · rw [ending_strands step live0 live] at mem
      exact old y mem
    cases from_ with
    | terminate =>
      rw [HeldLive.terminateStrands step] at mem
      exact old y mem
    | host t =>
      obtain ⟨z, k, dest, writes, next, _, _, mem0, _, _, mode, strands⟩ := HostCalls.produced_strands step
      rw [strands] at mem
      rcases HostCalls.mem_setL mem with rfl | ⟨mem, _⟩
      · have was := old z mem0
        have tops := was.tops
        have stay := was.stay
        rw [mode] at tops stay
        refine ⟨?_, fun no => absurd rfl no, stay, fun g rest b frames o => .inr (linked z mem0 g rest b frames o)⟩
        rw [← targets_same (md := .host k dest writes next none)
          (md' := .host k dest writes next (some (env.inputs.hostOutcome z.origin k))) rfl z.frames] at tops
        exact tops
      · exact old y mem
    | strand t =>
      obtain ⟨u, es, raw⟩ := stepBy_next step
      have eq : m = commit u es := ReplaySteps.commitOf step raw
      obtain ⟨_, ⟨z, hz, _⟩, _⟩ := stepStrand_next_shape raw
      have zmem := List.mem_of_find?_eq_some hz
      have hy : y ∈ u.strands := by
        rw [eq] at mem
        exact mem
      have start : ∀ g, Ready m0 t g → Staged (R.source src) g.point := by
        rintro g ⟨_, z', hz', _, _, mode, rest, frames⟩
        obtain rfl := Option.some.inj (hz.symm.trans hz')
        have tops := (old z zmem).tops
        rw [mode, frames, targets_run] at tops
        exact tops.staged _ List.mem_cons_self
      have began : ∀ g store evs o hd q, Ready m0 t g →
          execRow z.reach (Code.rowAt (R.code src) g.point g.act) m0.store [] = .ok store evs (.atomicBegin o hd q) →
          g.point.phase = 0 → LastBegan (R.code src) (m0 :: before) g.act g.point.pos (hd.held o) := by
        intro g store evs o hd q ready row zero
        have own := ready_id h0.toLandsAt ready
        refine .now ⟨store, g, z, evs, o, hd, q, ?_, rfl, rfl, zero, ?_, row, rfl⟩
        · rw [own]
          exact ready
        · rw [own]
          exact hz
      rcases strand_keeps (c := R.started src entryStart received) hz live
          (old z zmem) (linked z zmem)
          (fun g ready ctl ends => ready_turns h0 covered described0 ready (start g ready) ctl ends)
          began raw y hy with same | keeps
      · exact old y same
      · exact keeps

/-- A strand's frames are of activations of its own origin.

It holds while no overlap site has begun its members, as `ExitHistory.frame_ids`
is stated of this run. With #2253 the frames of a member and of what it calls are of the
member's origin, on the stack of the strand that runs it. -/
theorem act_own {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m) {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env entryStart received m prior) {y : Strand SourcePt} (mem : y ∈ m.strands) :
    ∀ k ∈ y.frames, k.act.1 = y.id := by
  intro k kmem
  by_cases live : m.ended = none
  · exact ExitHistory.frame_ids h.landed.arrived live mem k kmem
  cases prior with
  | nil =>
    have start : m = Machine.start (R.started src entryStart received) := so.execution
    rw [start] at live
    exact absurd rfl live
  | cons m0 before =>
    obtain ⟨⟨from_, step⟩, _⟩ := execution_tail so.execution
    have live0 := running_of_stepAt step
    rw [ending_strands step live0 live] at mem
    exact ExitHistory.frame_ids (h.earlier so.execution (List.suffix_refl _)).source live0 mem k kmem

/-- Where a strand's top frame is in the statement at `b`, the strand holds the
object whose state the activation's record gives for the selected binding. -/
theorem open_held {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    (covered : RunsCovered) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m prior)
    {s : StrandId} {y : Strand SourcePt} (look : m.strand? s = some y)
    {f : Frame SourcePt} {rest : List (Frame SourcePt)} (frames : y.frames = f :: rest) {fn : SourceFn}
    (found : (R.source src).fn? f.point.fn = some fn) {s0 : Tree} (at_ : stmtAt fn.body f.point.pos = some s0)
    {b : SPos} (o : Open fn.body b f.point.pos f.point.phase)
    {t : Tree} (stands : stmtAt fn.body b = some t) {x : String} {target : Tree}
    (targets_ : (x, target) ∈ atomicTargets t.stmt) :
    ∃ obj r, obj ∈ y.holding ∧ recordOf R src (m :: prior) s f.readAct = some r ∧
      r.opened.lookup (Opening.openedAt b x).1 = some ⟨.state obj, []⟩ := by
  have ymem := List.mem_of_find?_eq_some look
  have kept := keeps covered prior m h so y ymem
  have opens : OpenAt (R.source src) b f.point := ⟨fn, found, o⟩
  have kind : t.stmt.prod = "atomic_stmt" := by
    have at' : AtomicAt fn.body b := by
      rcases o.2 with around | ⟨_, _, at'⟩
      · exact around.1
      · exact at'
    unfold AtomicAt Formed.prodAt at at'
    rw [stands, Option.map_some] at at'
    exact Option.some.inj at'
  -- The object is the one the activation last began the statement on.
  have began : LastBegan (R.code src) prior f.act b y.holding := by
    have tops := kept.tops
    rw [frames] at tops
    cases next : next? y.mode with
    | none =>
      have mode : y.mode = .run := by
        cases e : y.mode <;> rw [e] at next <;> first | rfl | cases next
      rw [mode, targets_run] at tops
      exact (tops.held _ List.mem_cons_self b opens).1
    | some q =>
      obtain ⟨there, free_⟩ := kept.stay f rest q b frames next opens
      rw [targets_waits next] at tops
      have same : objects y.mode y.holding = y.holding := by
        cases e : y.mode <;> rw [e] at free_ <;> first | rfl | cases free_
      rw [same] at tops
      exact (tops.held _ List.mem_cons_self b there).1
  -- A strand whose activation executes a row in the statement next.
  have ready_ : ∀ {n later g}, (n :: later) <:+ (m :: prior) → Ready n s g → OpenAt (R.source src) b g.point →
      g.point.fn = f.point.fn → (∃ s1, stmtAt fn.body g.point.pos = some s1) →
        ∃ r o', recordOf R src (n :: later) s g.readAct = some r ∧
        r.opened.lookup (Opening.openedAt b x).1 = some ⟨.state o', []⟩ ∧ Named (R.code src) later g.act b o' := by
    rintro n later g sub ready ⟨fn', found', o'⟩ same ⟨s1, at'⟩
    rw [same, found] at found'
    obtain rfl := Option.some.inj found'
    have hN := h.suffix so.execution sub
    have soN : DescribedSoFar (R := R) src env entryStart received n later := by
      rcases List.suffix_cons_iff.1 sub with eq | shorter
      · cases eq
        exact so
      · exact soFar_before so shorter
    suffices inside : AtomicInside.Inside b (g.point.pos, g.point.phase) by
      obtain ⟨r, i, record, place, bound⟩ := opened_inside covered later.length later n (Nat.le_refl _)
        hN soN s g ready fn b t x target (by rw [same]; exact found) stands kind targets_ inside
      exact ⟨r, i, record, place, bound.named⟩
    rcases o'.2 with around | ⟨eq, held, _⟩
    · exact .inl ((around.inBlock at').trans (List.dropLast_prefix _))
    · exact .inr ⟨eq.symm, AtomicInside.open_inside held⟩
  have fmem : f ∈ y.frames := by
    rw [frames]
    exact List.mem_cons_self
  by_cases top : Ready m s f
  · obtain ⟨r, o1, record, place, began1⟩ := ready_ (List.suffix_refl _) top opens rfl ⟨s0, at_⟩
    exact ⟨o1, r, began.contains began1, record, place⟩
  rcases kept.linked f rest b frames opens with ⟨live, mode, owes, going⟩ |
    ⟨made, earlier, g, sub, ready, act, name, o', later⟩
  · exact absurd ⟨live, y, look, going, owes, mode, rest, frames⟩ top
  have own : f.act.1 = s := (act_own h so ymem f fmem).trans (ExitOthers.strand_id look)
  rw [own] at ready
  simp only [own] at later
  have sub' := sub.trans (List.suffix_cons m prior)
  have readAt : ∀ {n later k}, (n :: later) <:+ (m :: prior) → Ready n s k → k.readAct = k.act := fun sub there =>
    read_ready (h.suffix so.execution sub) there
  -- The activation executed no row after `made`.
  have none_ : ∀ n' rest', (n' :: rest') <:+ (m :: prior) → earlier.length < rest'.length → ∀ k, k.act = f.act →
      ¬ Ready n' s k := by
    intro n' rest' within longer k same there
    rcases List.suffix_cons_iff.1 within with eq | shorter
    · cases eq
      refine top ?_
      obtain ⟨live, z, look', going, owes, mode, rest', frames'⟩ := id there
      obtain rfl := Option.some.inj (look.symm.trans look')
      rw [frames] at frames'
      obtain ⟨rfl, _⟩ := List.cons.inj frames'
      exact there
    · exact later n' rest' shorter longer k same there
  have there : ∃ s1, stmtAt fn.body g.point.pos = some s1 := by
    obtain ⟨_, fn1, s1, _, _, H⟩ := FormsProof.here_of (h.earlier so.execution sub) covered (so.before _ sub) ready
      (Option.isSome_iff_exists.2 ⟨fn, by rw [name]; exact found⟩)
    have eq := H.fn_
    rw [name, found] at eq
    obtain rfl := Option.some.inj eq
    exact ⟨s1, H.stands⟩
  obtain ⟨r, o1, record, place, began1⟩ := ready_ sub' ready o' name there
  have readG := readAt sub' ready
  have readF : f.readAct = f.act := (at_home h look fmem).1
  rw [act] at readG
  rw [readG] at record
  rw [act] at began1
  have began2 : Named (R.code src) prior f.act b o1 := by
    refine (began1.more ?_).over sub ?_
    · rintro ⟨k, there, _, pos, phase⟩
      rw [own] at there
      obtain rfl := ready_frame ready there
      obtain ⟨_, _, _, around | ⟨_, held, _⟩⟩ := o'
      · exact around.2.2 pos.symm
      · rcases held with held | held | held <;> exact absurd (phase.symm.trans held) (by decide)
    · rintro n' rest' within longer ⟨k, there, same, _⟩
      rw [own] at there
      exact later n' rest' within (by simp only [List.length_cons] at longer; omega) k same there
  have holds := began.contains began2
  obtain ⟨r2, now⟩ := record_of_ready (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
    (opens := (R.symbolic src).opens) prior m so.execution made earlier s g sub' ready
  obtain ⟨made', earlier', f', left, _, was⟩ := left_from (joinOf := (R.symbolic src).joinOf)
    (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) prior m so.execution s g.readAct r2 now
  have readF' := readAt left.1 left.2.1
  have act' : f'.act = f.act := by rw [← readF', left.2.2.1, readAt sub' ready, act]
  have len : earlier.length = earlier'.length := by
    rcases Nat.lt_trichotomy earlier.length earlier'.length with lt | eq | gt
    · exact absurd left.2.1 (none_ made' earlier' left.1 lt f' act')
    · exact eq
    · exact absurd ready (left.2.2.2 made earlier sub' gt g rfl)
  have same : made :: earlier = made' :: earlier' :=
    (List.suffix_of_suffix_length_le sub' left.1 (by simp [len])).eq_of_length (by simp [len])
  cases same
  rw [readAt sub' ready, act] at now was
  refine ⟨o1, r, holds, ?_, place⟩
  rw [readF]
  exact now.trans (was.symm.trans record)

end Execution

end DescribeProof.AtomicPoints

end Kernel
