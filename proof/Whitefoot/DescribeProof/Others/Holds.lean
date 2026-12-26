import Whitefoot.CallProof.FrameMoves
import Whitefoot.ConcurrencyProof.HeldLive
import Whitefoot.DescribeProof.Forms.Came
import Whitefoot.DescribeProof.Forms.Inside
import Whitefoot.DescribeProof.Forms.Start
import Whitefoot.DescribeProof.Others.LastBegan
import Whitefoot.DescribeProof.Others.Stages
import Whitefoot.OwnProofs.HostCalls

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

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.AtomicPoints

open CallProof Others Began
open AtomicInside (entries)

variable {src : Source} {K K' : ActId → SPos → ObjId → Prop} {hold : List ObjId} {a : ActId} {p n : SourcePt}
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
there `hold` is the object `K` gives. -/
structure Tops (src : Source) (K : ActId → SPos → ObjId → Prop) (hold : List ObjId) (T : List (ActId × SourcePt)) :
    Prop where
  staged : ∀ x ∈ T, Staged src x.2
  held : ∀ x ∈ T, ∀ b, OpenAt src b x.2 → ∃ o, K x.1 b o ∧ hold = [o]
  one : T.Pairwise fun x y => ∀ b c, OpenAt src b x.2 → ¬ OpenAt src c y.2

theorem Tops.nil : Tops src K hold [] :=
  ⟨fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), .nil⟩

theorem Tops.none_ (h : Tops src K [] T) : ∀ x ∈ T, ∀ b, ¬ OpenAt src b x.2 := by
  intro x mem b o
  obtain ⟨_, _, eq⟩ := h.held x mem b o
  cases eq

theorem Tops.drop {x : ActId × SourcePt} (h : Tops src K hold (x :: T)) : Tops src K hold T :=
  ⟨fun y mem => h.staged y (List.mem_cons_of_mem _ mem), fun y mem => h.held y (List.mem_cons_of_mem _ mem),
    (List.pairwise_cons.1 h.one).2⟩

theorem Tops.mono (h : Tops src K hold T) (more : ∀ x ∈ T, ∀ b, OpenAt src b x.2 → ∀ o, K x.1 b o → K' x.1 b o) :
    Tops src K' hold T :=
  ⟨h.staged, fun x mem b o => (h.held x mem b o).imp fun o' ⟨k, eq⟩ => ⟨more x mem b o o' k, eq⟩, h.one⟩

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
theorem Tops.begins {o : ObjId} (h : Tops src K [] ((a, p) :: T)) (staged : Staged src n)
    (began : ∀ b, OpenAt src b n → K a b o) : Tops src K [o] ((a, n) :: T) := by
  have below : ∀ x ∈ T, ∀ b, ¬ OpenAt src b x.2 := fun x mem => h.none_ x (List.mem_cons_of_mem _ mem)
  refine ⟨fun x mem => ?_, fun x mem b o' => ?_, List.pairwise_cons.2 ⟨fun y mem _ c _ => below y mem c,
    (List.pairwise_cons.1 h.one).2⟩⟩
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact staged
    · exact h.staged x (List.mem_cons_of_mem _ mem)
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨o, began b o', rfl⟩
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

/-- The object of the statement a strand is in or waits at. -/
def objects (md : Mode SourcePt) (hold : List ObjId) : List ObjId :=
  match md with
  | .atomic o _ _ _ => [o]
  | _ => hold

/-- A strand with the mode and the frames goes on where `Tops` says, holds no object
while it waits at a statement, and waits for joins, members or its host only where it
stays in the statement. -/
structure Keeps (src : Source) (K : ActId → SPos → ObjId → Prop) (hold : List ObjId) (md : Mode SourcePt)
    (fs : List (Frame SourcePt)) : Prop where
  tops : Tops src K (objects md hold) (targets md fs)
  idle : header? md ≠ none → hold = []
  stay : ∀ g rest n b, fs = g :: rest → next? md = some n → header? md = none → OpenAt src b g.point → OpenAt src b n

variable {md md' : Mode SourcePt} {f : Frame SourcePt} {fs gs : List (Frame SourcePt)}

theorem Keeps.running (h : Tops src K hold (targets .run fs)) : Keeps src K hold .run fs :=
  ⟨h, fun h => absurd rfl h, fun _ _ _ _ _ next => (nomatch next)⟩

theorem Keeps.mono (h : Keeps src K hold md fs)
    (more : ∀ x ∈ targets md fs, ∀ b, OpenAt src b x.2 → ∀ o, K x.1 b o → K' x.1 b o) : Keeps src K' hold md fs :=
  ⟨h.tops.mono more, h.idle, h.stay⟩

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
  goes : ∀ n ∈ ctl.continuations, Staged src n ∧ ∀ b, OpenAt src b n → (OpenAt src b p ∧ ∀ q, ctl ≠ .atomicEnd q) ∨
    (p.pos = b ∧ p.phase = 0 ∧ ∃ o hd, ctl = .atomicBegin o hd n)
  ends : ∀ n, ctl = .atomicEnd n → ∃ b, OpenAt src b p
  waits : ∀ n, (ctl = .join n ∨ (∃ d, ctl = .joinOne d n) ∨ ∃ ms cs, ctl = .overlap ms cs n) →
    ∀ b, OpenAt src b p → OpenAt src b n
  begins : ∀ e ∈ entries ctl, Shut src e

theorem Leads.turns {fn : SourceFn} {ctl : Control SourcePt} (h : Leads src fn p ctl) (found : src.fn? p.fn = some fn) :
    Turns src p ctl := by
  have name : ∀ n ∈ ctl.continuations, src.fn? n.fn = some fn := fun n mem => by
    rw [(h.goes n mem).1]
    exact found
  refine ⟨fun n mem => ⟨fun f there => ?_, ?_⟩, fun n eq => ?_, fun n eq => ?_, h.begins⟩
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

section Step

variable {env : Env} {m u : Machine SourcePt}

theorem control_keeps {st : Strand SourcePt} {ctl : Control SourcePt} {accs : List Access} {eff es : List Effect}
    (frames : st.frames = f :: fs) (run : st.mode = .run) (old : Keeps src K st.holding .run (f :: fs))
    (turns : Turns src f.point ctl) (began : ∀ o hd q, ctl = .atomicBegin o hd q → f.point.phase = 0 → K f.act f.point.pos o)
    (ok : applyControl env m st f fs ctl accs eff = .next u es) :
    ∀ t ∈ u.strands, t ∈ m.strands ∨ Keeps src K t.holding t.mode t.frames := by
  have tops : Tops src K st.holding ((f.act, f.point) :: targets .run fs) := by
    have h := old.tops
    rw [targets_run] at h
    exact h
  have one : ∀ {X : Strand SourcePt}, u.strands = Strands.setL m.strands X → Keeps src K X.holding X.mode X.frames →
      ∀ t ∈ u.strands, t ∈ m.strands ∨ Keeps src K t.holding t.mode t.frames := by
    intro X e h t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr h
    · exact .inl old
  have next : ∀ {q}, q ∈ ctl.continuations → (∀ o hd n, ctl ≠ .atomicBegin o hd n) → Tops src K st.holding
      ((f.act, q) :: targets .run fs) := fun mem ne => tops.goes (turns.goes _ mem).1 fun b o =>
    ((turns.goes _ mem).2 b o).elim (·.1) fun ⟨_, _, o', hd, eq⟩ => absurd eq (ne o' hd _)
  have goes : ∀ {q kids}, q ∈ ctl.continuations → (∀ o hd n, ctl ≠ .atomicBegin o hd n) →
      Keeps src K st.holding st.mode ({ f with point := q, children := kids } :: fs) := by
    intro q kids mem ne
    rw [run]
    refine .running ?_
    rw [targets_run]
    exact next mem ne
  have enters : ∀ {q r : SourcePt} {kids} {md : Mode SourcePt}, q ∈ ctl.continuations →
      (∀ o hd n, ctl ≠ .atomicBegin o hd n) → next? md = some q → header? md = none → objects md st.holding = st.holding →
      (∀ b, OpenAt src b r → OpenAt src b q) →
      Keeps src K st.holding md ({ f with point := r, children := kids } :: fs) := by
    intro q r kids md mem ne to free same stays
    refine ⟨?_, fun h => absurd free h, fun g rest n b eq to' _ o => ?_⟩
    · rw [same, targets_waits to]
      exact next mem ne
    · obtain rfl := Option.some.inj (to.symm.trans to')
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact stays b o
  have shutOne : ∀ {e : SourcePt} {k : Frame SourcePt}, e ∈ entries ctl → k.point = e →
      ∀ x ∈ targets .run [k], Shut src x.2 := by
    intro e k mem at_ x there
    obtain rfl := List.mem_singleton.1 there
    show Shut src k.point
    rw [at_]
    exact turns.begins e mem
  cases ctl with
  | goto q => exact one (Strands.goto_strands ok) (goes List.mem_cons_self fun _ _ _ => nofun)
  | call entry args dests resume =>
    refine one (Strands.call_strands ok) ?_
    show Keeps src K st.holding st.mode _
    rw [run]
    refine .running ?_
    rw [targets_run, targets_run]
    exact Tops.above (L := [_]) (next List.mem_cons_self fun _ _ _ => nofun) fun x mem => by
      obtain rfl := List.mem_singleton.1 mem
      exact turns.begins entry List.mem_cons_self
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨rfl, _, _, e⟩ | ⟨rfl, _, _, e⟩ | ⟨g, rest, rfl, e⟩
    · intro t ht
      rw [same] at ht
      exact .inl ht
    all_goals
      refine one e ?_
      show Keeps src K st.holding st.mode _
      rw [run]
      exact .running tops.drop
  | tail entry args rel =>
    refine one (ReplaySteps.tail_strands ok) ?_
    show Keeps src K st.holding st.mode _
    rw [run]
    refine .running ?_
    rw [targets_run]
    exact Tops.above (L := [_]) tops.drop fun x mem => by
      obtain rfl := List.mem_singleton.1 mem
      exact turns.begins entry List.mem_cons_self
  | start entry args dest q walk =>
    obtain ⟨S, e, _, hf, _, mode, _⟩ := Strands.start_strands ok
    intro t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr (goes List.mem_cons_self fun _ _ _ => nofun)
    · rcases List.mem_append.mp old with old | born
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp born
        refine .inr ?_
        rw [mode, hf]
        refine .running ?_
        rw [← List.append_nil (targets .run _)]
        exact Tops.nil.above (shutOne List.mem_cons_self rfl)
  | join q =>
    exact one (Strands.join_strands ok) (enters List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl
      (turns.waits q (.inl rfl)))
  | joinOne dest q =>
    obtain ⟨_, _, _, _, _, e⟩ := Strands.joinOne_strands ok
    exact one e (enters List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl (turns.waits q (.inr (.inl ⟨dest, rfl⟩))))
  | overlap members cells q =>
    cases choice : env.overlap f.origin (m.counts f.origin).sites with
    | false =>
      refine one (ReplaySteps.inOrder_strands choice ok) ?_
      show Keeps src K st.holding st.mode _
      rw [run]
      refine .running ?_
      rw [targets_append, targets_run]
      refine Tops.above (next List.mem_cons_self fun _ _ _ => nofun) fun x mem => ?_
      obtain ⟨k, there, rfl⟩ := run_targets mem
      exact turns.begins _ (inOrder_points _ _ _ _ _ k there).1
    | true =>
      simp only [applyControl, choice, ↓reduceIte] at ok
      cases ok
      intro t ht
      rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
      · refine .inr ?_
        show Keeps src K st.holding (.joining _ cells q) st.frames
        rw [frames]
        exact enters (r := f.point) (kids := f.children) List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl
          (turns.waits q (.inr (.inr ⟨members, cells, rfl⟩)))
      · rcases members_born _ _ _ _ _ _ _ _ t old with old | ⟨mode, _, g, hf, _, mem, _⟩
        · exact .inl old
        · refine .inr ?_
          rw [mode, hf]
          refine .running ?_
          rw [← List.append_nil (targets .run _)]
          exact Tops.nil.above (shutOne mem rfl)
  | create kind walk value dest q =>
    exact one (Strands.ctlCreate_strands ok) (goes List.mem_cons_self fun _ _ _ => nofun)
  | share o dest q => exact one (Strands.ctlShare_strands ok) (goes List.mem_cons_self fun _ _ _ => nofun)
  | close handle dest q =>
    obtain ⟨_, _, _, e⟩ := ReplaySteps.close_strands ok
    exact one e (goes List.mem_cons_self fun _ _ _ => nofun)
  | scopeExit ends' rel q =>
    obtain ⟨_, e⟩ := Strands.scopeExit_strands ok
    exact one e (goes List.mem_cons_self fun _ _ _ => nofun)
  | atomicBegin target header q =>
    obtain ⟨none_, e⟩ := Strands.ctlAtomicBegin_strands ok
    refine one e ?_
    show Keeps src K st.holding (.atomic target header [] q) st.frames
    rw [frames]
    refine ⟨?_, fun _ => none_, fun _ _ _ _ _ _ no => nomatch no⟩
    show Tops src K [target] _
    rw [targets_waits rfl]
    have closed := tops
    rw [none_] at closed
    refine closed.begins (turns.goes q List.mem_cons_self).1 fun b o => ?_
    rcases (turns.goes q List.mem_cons_self).2 b o with ⟨o', _⟩ | ⟨rfl, zero, _⟩
    · exact absurd o' (closed.none_ _ List.mem_cons_self b)
    · exact began target header q rfl zero
  | atomicEnd q =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicEnd_strands ok
    refine one e ?_
    show Keeps src K [] st.mode _
    rw [run]
    refine .running ?_
    rw [targets_run]
    refine tops.ends (turns.goes q List.mem_cons_self).1 (turns.ends q rfl) fun b o => ?_
    rcases (turns.goes q List.mem_cons_self).2 b o with ⟨_, ne⟩ | ⟨_, _, _, _, eq⟩
    · exact ne q rfl
    · cases eq
  | host fn args waits dest writes q =>
    cases waits with
    | false => exact one (ReplaySteps.hostNow_strands rfl ok) (goes List.mem_cons_self fun _ _ _ => nofun)
    | true =>
      simp only [applyControl, ↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        intro t ht
        rcases CleanupReached.mem_set ht with rfl | ⟨old, _⟩
        · exact .inr (enters (kids := f.children) List.mem_cons_self (fun _ _ _ => nofun) rfl rfl rfl fun _ o => o)
        · rw [Machine.emit_strands, Strands.setCounts_strands] at old
          exact .inl old
  | input dest q => exact one (ReplaySteps.input_strands ok) (goes List.mem_cons_self fun _ _ _ => nofun)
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
theorem strand_keeps {x : Strand SourcePt} {es : List Effect} (here : m.strand? s = some x)
    (old : Keeps src K x.holding x.mode x.frames)
    (turns : ∀ g, Ready m s g → ∀ ctl, Ends c g ctl → Turns src g.point ctl)
    (began : ∀ g store evs o hd q, Ready m s g →
      execRow x.reach (Code.rowAt c g.point g.act) m.store [] = .ok store evs (.atomicBegin o hd q) →
      g.point.phase = 0 → K g.act g.point.pos o)
    (ok : stepStrand c env m s = .next u es) : ∀ t ∈ u.strands, t ∈ m.strands ∨ Keeps src K t.holding t.mode t.frames := by
  obtain ⟨going, ⟨x', here', live⟩, room⟩ := stepStrand_next_shape ok
  obtain rfl := Option.some.inj (here.symm.trans here')
  have running : m.ended = none := by
    cases e : m.ended with
    | none => rfl
    | some _ => rw [e] at going; cases going
  have one : ∀ {v : Machine SourcePt} {X : Strand SourcePt}, v.strands = Strands.setL m.strands X →
      Keeps src K X.holding X.mode X.frames → ∀ t ∈ v.strands, t ∈ m.strands ∨ Keeps src K t.holding t.mode t.frames := by
    intro v X e h t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr h
    · exact .inl old
  have set : ∀ {v : Machine SourcePt} {X : Strand SourcePt}, v.strands = m.strands → Keeps src K X.holding X.mode X.frames →
      ∀ t ∈ (v.setStrand X).strands, t ∈ m.strands ∨ Keeps src K t.holding t.mode t.frames := fun e h =>
    one (by rw [Strands.setStrand_strands, e]) h
  have leaves : ∀ {st : Strand SourcePt} {p : SourcePt}, st.frames = x.frames → st.mode = .run →
      st.holding = objects x.mode x.holding → next? x.mode = some p →
      Keeps src K (st.goto p).holding (st.goto p).mode (st.goto p).frames := by
    intro st p hf hm hh hp
    have tops := old.tops
    unfold Strand.goto
    split
    · rename_i g rest e
      show Keeps src K st.holding st.mode ({ g with point := p } :: rest)
      rw [hm, hh]
      refine .running ?_
      rw [targets_run]
      rw [← hf, e, targets_waits hp] at tops
      exact tops
    · rename_i e
      rw [hm, e]
      exact .running .nil
  by_cases owes : x.pending = []
  · cases mode : x.mode with
    | run =>
      cases frames : x.frames with
      | nil =>
        unfold stepStrand at ok
        simp only [going, here, room, live, owes, mode, Bool.false_eq_true, ↓reduceIte] at ok
        unfold rowStep at ok
        simp only [frames] at ok
        cases ok
      | cons f fs =>
        obtain ⟨store, evs, ctl, row, ctl_⟩ := ReplaySteps.rowRaw ok here owes mode frames
        have ready : Ready m s f := ⟨running, x, here, live, owes, mode, fs, frames⟩
        rw [mode, frames] at old
        have all := control_keeps (st := { x with steps := x.steps + 1 }) frames mode old
          (turns f ready ctl ⟨_, _, _, _, row⟩) (fun o hd q eq zero => by
            rw [eq] at row
            exact began f store evs o hd q ready row zero) ctl_
        intro t ht
        rcases all t ht with same | keeps
        · refine .inl ?_
          have strands : (ReplaySteps.rowMachine m x.id store evs).strands = m.strands :=
            ReplaySteps.rowMachine_strands _ _ _ _
          rw [strands] at same
          exact same
        · exact .inr keeps
    | joining ids cells next =>
      exact one (ReplaySteps.joining_strands going here live room owes mode ok)
        (leaves rfl rfl (by rw [mode]; rfl) (by rw [mode]; rfl))
    | host k dest writes next produced =>
      exact one (ReplaySteps.resume_strands going here live room owes mode ok)
        (leaves rfl rfl (by rw [mode]; rfl) (by rw [mode]; rfl))
    | atomic o h seen next =>
      have none_ : x.holding = [] := old.idle (by rw [mode]; exact nofun)
      have tops := old.tops
      rw [mode] at tops
      unfold stepStrand at ok
      simp only [going, here, room, live, owes, mode, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [atomicStep] at ok
      have stays : ∀ seen', Keeps src K x.holding (.atomic o h seen' next) x.frames := fun seen' =>
        ⟨by rw [targets_same (md := .atomic o h seen next) (md' := .atomic o h seen' next) rfl]; exact tops, fun _ => none_,
          fun _ _ _ _ _ _ no => nomatch no⟩
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok
           exact set (Machine.emit_strands _ _ _) (stays _))
        | (cases ok
           exact set rfl (stays _))
        | (cases ok
           exact set (Machine.emit_strands _ _ _) (leaves rfl rfl (by rw [mode]; rfl) (by rw [mode]; rfl)))
  · cases p : x.pending with
    | nil => exact absurd p owes
    | cons job rest =>
      rw [stepStrand_pending going here live room p] at ok
      rcases ReplaySteps.pending_strands ok with ⟨_, _, _, e⟩ | ⟨_, _, e⟩
      · exact one e old
      · exact one e old

end Step

/-! ## An execution -/

section Execution

variable {R : Reader} {src : SourceProgram} {env : Env}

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
  obtain ⟨f, _, live, around | ⟨_, seven, _⟩⟩ := o
  · exact around.2.2 pos.symm
  · exact absurd (phase.symm.trans seven) (by decide)

/-- Where the controls of the row a strand executes next lead. -/
theorem ready_turns {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.code src) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env m prior)
    (described : R.Described src env (m :: prior)) {s : StrandId} {g : Frame SourcePt} (ready : Ready m s g)
    (staged : Staged (R.source src) g.point) (ctl : Control SourcePt) (ends : Ends (R.code src) g ctl) :
    Turns (R.source src) g.point ctl := by
  obtain ⟨strand, fn, s0, st0, inputs, H⟩ := FormsProof.here_of h covered free so described ready
  obtain ⟨reach, before, after, evs, ran⟩ := ends
  rcases H.row with row | row
  · rw [row] at ran
    exact (own_execRow_finishes reach (sourceRow_leads h.rows.texts H.fn_ H.caller (not_nested h.accepts.contexts H.mem)
      (staged fn H.fn_)) ran).turns H.fn_
  · rw [row] at ran
    cases ran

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

/-- A strand of a described execution goes on in a statement in one activation at
most, and holds the object that activation last began it on. -/
theorem keeps {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.code src) env) : ∀ (prior : List (Machine SourcePt))
    (m : Machine SourcePt), DescribedSoFar (R := R) src env m prior → ∀ y ∈ m.strands,
      Keeps (R.source src) (LastBegan (R.code src) prior) y.holding y.mode y.frames := by
  intro prior
  induction prior with
  | nil =>
    intro m so y mem
    have start : m = Machine.start (R.code src) := so.execution
    rw [start] at mem
    obtain rfl := List.mem_singleton.1 mem
    refine .running ?_
    rw [← List.append_nil (targets .run _)]
    refine Tops.nil.above fun x mem => ?_
    obtain rfl := List.mem_singleton.1 mem
    exact first_shut
  | cons m0 before ih =>
    intro m so y mem
    have so0 := soFar_before so (List.suffix_refl _)
    have described0 : R.Described src env (m0 :: before) := so.before _ (List.suffix_refl _)
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail so.execution
    have live0 := running_of_stepAt step
    have reached := newest_reached earlier
    have reach0 := (owned_reached h free reached).1
    have structs := FrameReach.struct_reaches reached
    -- What was so of a strand is so with the machine it is of.
    have old : ∀ z ∈ m0.strands,
        Keeps (R.source src) (LastBegan (R.code src) (m0 :: before)) z.holding z.mode z.frames := by
      intro z zmem
      refine (ih m0 so0 z zmem).mono fun x there b o _ began => began.more ?_
      obtain ⟨k, kmem, kact⟩ := targets_frame there
      have zid : z.id = x.1.1 := by
        rw [← kact]
        exact (ExitHistory.frame_ids reach0 live0 zmem k kmem).symm
      refine open_away (z := z) ?_ (strand_listed (R := w.realized src env) reach0.2.2.1 zmem zid) there o
      have once := structs.once z zmem
      unfold FrameReach.owned at once
      have acts : (FrameReach.keys z).map (·.1) = z.frames.map (·.act) := by
        unfold FrameReach.keys FrameReach.key
        rw [List.map_map]
        rfl
      rw [acts] at once
      exact (List.nodup_append.1 once).1
    cases from_ with
    | terminate =>
      rw [HeldLive.terminateStrands step] at mem
      exact old y mem
    | host t =>
      obtain ⟨z, k, dest, writes, next, _, _, mem0, _, _, mode, strands⟩ := HostCalls.produced_strands step
      rw [strands] at mem
      rcases HostCalls.mem_setL mem with rfl | ⟨mem, _⟩
      · have was := old z mem0
        rw [mode] at was
        refine ⟨?_, fun no => absurd rfl no, was.stay⟩
        have tops := was.tops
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
          g.point.phase = 0 → LastBegan (R.code src) (m0 :: before) g.act g.point.pos o := by
        intro g store evs o hd q ready row zero
        have own := ready_id h free reached ready
        refine .now ⟨g, z, store, evs, hd, q, ?_, rfl, rfl, zero, ?_, row⟩
        · rw [own]
          exact ready
        · rw [own]
          exact hz
      rcases strand_keeps (c := R.code src) hz (old z zmem)
          (fun g ready ctl ends => ready_turns h covered free so0 described0 ready (start g ready) ctl ends)
          began raw y hy with same | keeps
      · exact old y same
      · exact keeps

end Execution

end DescribeProof.AtomicPoints

end Kernel
