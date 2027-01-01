module

public import Whitefoot.DescribeProof.Others.Home
public import Whitefoot.ConcurrencyProof.AtomicInside
public import Whitefoot.DescribeProof.Continued
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.Forms.Start

/-!
# The points a strand's activations are at (part L8, #2123)

A strand goes on at a point inside the block of an atomic statement only in an
activation that executed a row before (`came`): a function's first point is inside
none, and a row's step begins an activation at such a point only.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Began

open AtomicInside CallProof Others StrandLocal

section Targets

variable {P : Type}

theorem targets_same {md md' : Mode P} (goes : next? md' = next? md) (fs : List (Frame P)) :
    targets md' fs = targets md fs := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    unfold targets
    rw [goes]

theorem run_targets {fs : List (Frame P)} {x : ActId × P} (h : x ∈ targets .run fs) :
    ∃ f ∈ fs, x = (f.act, f.point) := by
  cases fs with
  | nil => cases h
  | cons f fs =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨f, List.mem_cons_self, rfl⟩
    · obtain ⟨k, there, rfl⟩ := List.mem_map.1 h
      exact ⟨k, List.mem_cons_of_mem _ there, rfl⟩

theorem mem_targets {fs : List (Frame P)} {f : Frame P} (h : f ∈ fs) : (f.act, f.point) ∈ targets .run fs := by
  cases fs with
  | nil => cases h
  | cons k fs =>
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)

theorem targets_frame {md : Mode P} {fs : List (Frame P)} {x : ActId × P} (h : x ∈ targets md fs) :
    ∃ f ∈ fs, f.act = x.1 := by
  cases fs with
  | nil => cases h
  | cons f fs =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨f, List.mem_cons_self, rfl⟩
    · obtain ⟨k, there, rfl⟩ := List.mem_map.1 h
      exact ⟨k, List.mem_cons_of_mem _ there, rfl⟩

variable {C : Type} [Code C P] {c : C} {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}

/-- A strand that does not run goes on where it did. -/
theorem wait_targets (move : Move c new fs md gs md') (waits : md ≠ .run) :
    ∀ x ∈ targets md' gs, x ∈ targets md fs := by
  cases move with
  | still goes _ _ =>
    intro x mem
    rwa [targets_same goes] at mem
  | leave goes =>
    intro x mem
    unfold targets
    rw [goes]
    exact mem
  | leaveNone => exact fun x mem => nomatch mem
  | _ => exact absurd rfl waits

/-- Each activation of a strand after a move was there before, or is new. -/
theorem move_acts (move : Move c new fs md gs md') : ∀ k ∈ gs, (∃ f ∈ fs, f.act = k.act) ∨ new k.act := by
  have old : ∀ {fs : List (Frame P)} {k : Frame P}, k ∈ fs → (∃ f ∈ fs, f.act = k.act) ∨ new k.act :=
    fun mem => .inl ⟨_, mem, rfl⟩
  have head : ∀ {f k : Frame P} {fs : List (Frame P)}, f.act = k.act → (∃ f' ∈ f :: fs, f'.act = k.act) ∨ new k.act :=
    fun same => .inl ⟨_, List.mem_cons_self, same⟩
  have below : ∀ {f k : Frame P} {fs : List (Frame P)}, k ∈ fs → (∃ f' ∈ f :: fs, f'.act = k.act) ∨ new k.act :=
    fun mem => .inl ⟨_, List.mem_cons_of_mem _ mem, rfl⟩
  cases move with
  | still _ _ _ => exact fun k mem => old mem
  | leaveNone => exact fun k mem => nomatch mem
  | leave _ | next _ _ | enter _ _ _ _ _ _ =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact head rfl
    · exact below mem
  | call _ fresh =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inr fresh
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact head rfl
      · exact below mem
  | inOrder _ all =>
    intro k mem
    rcases List.mem_append.1 mem with mem | mem
    · exact .inr (all k mem).2.2.1
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact head rfl
      · exact below mem
  | ret _ => exact fun k mem => below mem
  | tail _ fresh =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inr fresh
    · exact below mem

end Targets

section Came

variable {src : Source} {ms : List (Machine SourcePt)}

/-- The point fits its statement, and is inside no atomic statement unless the
activation executed a row in one of the machines. -/
def Came (src : Source) (ms : List (Machine SourcePt)) (x : ActId × SourcePt) : Prop :=
  (∀ f, src.fn? x.2.fn = some f → Fit f.body (x.2.pos, x.2.phase)) ∧
    (Aside src x.2 ∨ ∃ n rest g, (n :: rest) <:+ ms ∧ Ready n x.1.1 g ∧ g.act = x.1)

theorem aside_came {a : ActId} {e : SourcePt} (h : Aside src e) : Came src ms (a, e) :=
  ⟨fun f fn => (h f fn).2.1, .inl h⟩

theorem came_later {x : ActId × SourcePt} {m : Machine SourcePt} (h : Came src ms x) : Came src (m :: ms) x :=
  ⟨h.1, h.2.imp_right fun ⟨n, rest, g, sub, there⟩ => ⟨n, rest, g, sub.trans (List.suffix_cons _ _), there⟩⟩

/-- Where the controls of a frame's row lead: to points that fit their statements,
and to entries inside no atomic statement. -/
def Leads {C : Type} [Code C SourcePt] (c : C) (src : Source) (g : Frame SourcePt) : Prop :=
  ∀ ctl, Ends c g ctl → (∀ n ∈ ctl.continuations, ∀ f, src.fn? n.fn = some f → Fit f.body (n.pos, n.phase)) ∧
    ∀ e ∈ entries ctl, Aside src e

variable {C : Type} [Code C SourcePt] {c : C} {new : ActId → Prop} {g : Frame SourcePt} {fs gs : List (Frame SourcePt)}
  {md : Mode SourcePt}

theorem move_came (move : Move c new (g :: fs) .run gs md) (leads : Leads c src g)
    (here : ∃ n rest k, (n :: rest) <:+ ms ∧ Ready n g.act.1 k ∧ k.act = g.act)
    (old : ∀ x ∈ targets .run (g :: fs), Came src ms x) : ∀ x ∈ targets md gs, Came src ms x := by
  have below : ∀ k ∈ fs, Came src ms (k.act, k.point) := fun k mem => old _ (mem_targets (List.mem_cons_of_mem _ mem))
  have goes : ∀ {ctl n}, Ends c g ctl → n ∈ ctl.continuations → Came src ms (g.act, n) := fun ends mem =>
    ⟨(leads _ ends).1 _ mem, .inr here⟩
  cases move with
  | still same _ _ =>
    intro x mem
    rw [targets_same same] at mem
    exact old x mem
  | leave same => simp [next?] at same
  | next ends mem =>
    intro x there
    obtain ⟨k, kept, rfl⟩ := run_targets there
    rcases List.mem_cons.1 kept with rfl | kept
    · exact goes ends mem
    · exact below k kept
  | enter ends mem same _ _ _ =>
    intro x there
    rcases List.mem_cons.1 there with rfl | there
    · rw [same]
      exact goes ends mem
    · obtain ⟨k, kept, rfl⟩ := List.mem_map.1 there
      exact below k kept
  | call ends _ =>
    intro x there
    obtain ⟨k, kept, rfl⟩ := run_targets there
    rcases List.mem_cons.1 kept with rfl | kept
    · exact aside_came ((leads _ ends).2 _ List.mem_cons_self)
    · rcases List.mem_cons.1 kept with rfl | kept
      · exact goes ends List.mem_cons_self
      · exact below k kept
  | inOrder ends all =>
    intro x there
    obtain ⟨k, kept, rfl⟩ := run_targets there
    rcases List.mem_append.1 kept with kept | kept
    · exact aside_came ((leads _ ends).2 _ (all k kept).1)
    · rcases List.mem_cons.1 kept with rfl | kept
      · exact goes ends List.mem_cons_self
      · exact below k kept
  | ret _ =>
    intro x there
    obtain ⟨k, kept, rfl⟩ := run_targets there
    exact below k kept
  | tail ends _ =>
    intro x there
    obtain ⟨k, kept, rfl⟩ := run_targets there
    rcases List.mem_cons.1 kept with rfl | kept
    · exact aside_came ((leads _ ends).2 _ List.mem_cons_self)
    · exact below k kept

theorem born_came {y : Strand SourcePt} (born : Born c new (g :: fs) y) (leads : Leads c src g) :
    ∀ x ∈ targets y.mode y.frames, Came src ms x := by
  obtain ⟨mode, f, rest, k, eq, frames, _, _, how⟩ := born
  obtain ⟨rfl, _⟩ := List.cons.inj eq
  rw [mode, frames]
  intro x there
  obtain ⟨k', kept, rfl⟩ := run_targets there
  obtain rfl := List.mem_singleton.1 kept
  rcases how with ⟨entry, args, dest, next, walk, ends, at_, _⟩ | ⟨members, cells, next, ends, at_, _⟩
  · rw [at_]
    exact aside_came ((leads _ ends).2 _ List.mem_cons_self)
  · exact aside_came ((leads _ ends).2 _ at_)

/-- A source's first point is inside no atomic statement. -/
theorem first_aside : Aside src src.entryPt := by
  unfold Source.entryPt
  cases main : src.fn? "main" with
  | none =>
    intro f found
    rw [show src.fn? "main" = some f from found] at main
    cases main
  | some f =>
    have name : f.name = "main" := beq_iff_eq.1 (List.find?_some (p := fun g : SourceFn => g.name == "main") main)
    exact entry_aside (ps := (entryWith f).2) (by rw [name]; exact main) rfl

end Came

section Execution

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- The positions that a control can reach, including the intermediate
point that holds the references of a launch. Its caller tag is immaterial
to containment in an atomic block. -/
def Continues (src : Source) (fn : SourceFn) (p : SourcePt) (ctl : Control SourcePt) : Prop :=
  (∀ n ∈ ctl.continuations, n.fn = p.fn ∧
    AtomicInside.Goes fn.body (∃ o hd, ctl = .atomicBegin o hd n) (p.pos, p.phase) (n.pos, n.phase)) ∧
    ∀ e ∈ entries ctl, Aside src e

private theorem header_continues {fn : SourceFn} {p : SourcePt}
    (other : Formed.prodAt fn.body p.pos ≠ some "atomic_stmt") (act : ActId) :
    RowFinishes (Continues (R.source src) fn p) (loopHeaderRow fn p act) := by
  have moves : ∀ q : SourcePt, q.fn = p.fn → q.pos = p.pos → RunChains.Later q.phase →
      Continues (R.source src) fn p (.goto q) := by
    intro q name pos later
    refine ⟨fun n mem => ?_, fun _ mem => nomatch mem⟩
    have eq : n = q := List.mem_singleton.mp mem
    subst n
    refine ⟨name, ?_⟩
    rw [pos]
    exact goes_phase other (.inl later)
  unfold loopHeaderRow
  split
  · exact .outside _
  · refine .read _ _ fun _ => .read _ _ fun _ => ?_
    split
    · split
      · refine readRefs_finishes _ ?_ _ _
        intro refs
        refine .finish _ ?_
        exact moves _ rfl rfl (show RunChains.Later loopLaunchPhase by decide)
      · refine .finish _ ?_
        exact moves _ rfl rfl (show RunChains.Later (leavePhase 1) by decide)
    · exact .outside _

/-- The controls of the row a strand executes next lead where `Leads` says. -/
theorem ready_leads {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : RunsAt w permits src env entryStart received m)
    (covered : RunsCovered) {prior : List (Machine SourcePt)}
    (described : R.Described src env entryStart (m :: prior)) {s : StrandId} {g : Frame SourcePt} (ready : Ready m s g)
    (source : R.InSource src g.point) (fit : ∀ f, (R.source src).fn? g.point.fn = some f → Fit f.body (g.point.pos, g.point.phase)) :
    Leads (R.code src) (R.source src) g ∧ ∃ fn, (R.source src).fn? g.point.fn = some fn ∧ g.point.caller = none ∧
      ∀ ctl, Ends (R.code src) g ctl → Continues (R.source src) fn g.point ctl := by
  obtain ⟨strand, fn, s0, st0, inputs, H⟩ := FormsProof.here_of h covered described ready source
  have follows : ∀ ctl, Ends (R.code src) g ctl → Continues (R.source src) fn g.point ctl := by
    rintro ctl ⟨reach, before, after, evs, ran⟩
    have plain : Code.rowAt (R.code src) g.point g.act =
        sourceRowOf (R.params src) (R.source src) posInfo g.point g.act →
          Continues (R.source src) fn g.point ctl := by
      intro row
      rw [row] at ran
      have main := own_execRow_finishes reach (sourceRow_follows h.rows.texts H.fn_ H.caller (fit fn H.fn_)) ran
      exact ⟨fun n mem => ⟨(main.1 n mem).1, (main.1 n mem).2.2⟩, main.2⟩
    rcases H.shape with row | ⟨_, prep⟩ | ⟨phase, row⟩
    · exact plain row
    · obtain ⟨refs, rfl⟩ := (prep _ _).1 _ _ _ ran
      refine ⟨fun n mem => ?_, fun _ mem => nomatch mem⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, ⟨fun _ _ inside => .inl inside, fit fn H.fn_, RunChains.near_same, .inr rfl⟩⟩
    · rcases H.site_header h.static phase with loop | source
      · rw [row] at ran
        refine own_execRow_finishes reach (header_continues (R := R) (src := src) (fun atomic => ?_) _) ran
        rw [Formed.prodAt, H.stands, Option.map_some, loop] at atomic
        exact absurd (Option.some.inj atomic) (by decide)
      · exact plain source
  refine ⟨fun ctl ends => ⟨fun n mem f found => ?_, (follows ctl ends).2⟩, fn, H.fn_, H.caller, follows⟩
  obtain ⟨same, goes⟩ := (follows ctl ends).1 n mem
  rw [same, H.fn_] at found
  cases found
  exact goes.fit

/-- Each point a strand's activations go on at fits its statement, and is inside no
atomic statement unless the activation executed a row before. -/
theorem came {w : Witness R} {permits : HostPermits} (covered : RunsCovered) : ∀ (prior : List (Machine SourcePt))
    (m : Machine SourcePt), LandsAt w permits src env entryStart received m → DescribedSoFar (R := R) src env entryStart received m prior → m.ended = none → ∀ y ∈ m.strands,
      ∀ x ∈ targets y.mode y.frames, Came (R.source src) prior x := by
  intro prior
  induction prior with
  | nil =>
    intro m _ so _ y mem x there
    have start : m = Machine.start (R.started src entryStart received) := so.execution
    rw [start] at mem
    obtain rfl := List.mem_singleton.1 mem
    obtain ⟨k, kept, rfl⟩ := run_targets there
    obtain rfl := List.mem_singleton.1 kept
    exact aside_came first_aside
  | cons m0 before ih =>
    intro m h so live y mem x there
    have so0 := soFar_before so (List.suffix_refl _)
    have described0 : R.Described src env entryStart (m0 :: before) := so.before _ (List.suffix_refl _)
    obtain ⟨⟨from_, step⟩, _⟩ := execution_tail so.execution
    have live0 := running_of_stepAt step
    have h0 := h.earlier so.execution (List.suffix_refl _)
    have old := ih m0 h0.toLandsAt so0 live0
    have reach0 := h0.source
    have reach := h.landed.arrived
    cases from_ with
    | terminate =>
      rw [HeldLive.terminateStrands step] at mem
      exact came_later (old y mem x there)
    | host t =>
      obtain ⟨z, k, dest, writes, next, _, _, mem0, _, _, mode, strands⟩ := HostCalls.produced_strands step
      rw [strands] at mem
      rcases HostCalls.mem_setL mem with rfl | ⟨mem, _⟩
      · refine came_later (old z mem0 x ?_)
        rw [mode, ← targets_same (md := .host k dest writes next none)
          (md' := .host k dest writes next (some (env.inputs.hostOutcome z.origin k))) rfl z.frames]
        exact there
      · exact came_later (old y mem x there)
    | strand t =>
      obtain ⟨u, es, raw⟩ := stepBy_next step
      have eq : m = commit u es := ReplaySteps.commitOf step raw
      obtain ⟨_, ⟨z, hz, going⟩, _⟩ := stepStrand_next_shape raw
      have zmem := List.mem_of_find?_eq_some hz
      have zid : z.id = t := ExitOthers.strand_id hz
      have hy : y ∈ u.strands := by
        rw [eq] at mem
        exact mem
      rcases strand_moves (c := R.started src entryStart received)
          (new := fun _ => m0.ended = none ∧ z.pending = [] ∧ z.mode = .run) hz
          (fun _ _ l p r => ⟨l, p, r⟩) raw y hy with same | moved
      · exact came_later (old y same x there)
      by_cases hr : ∃ g rest, z.frames = g :: rest ∧ Ready m0 t g
      · obtain ⟨g, rest, frames, ready⟩ := hr
        have mode : z.mode = .run := by
          obtain ⟨_, z', hz', _, _, run, _⟩ := id ready
          obtain rfl := Option.some.inj (hz.symm.trans hz')
          exact run
        have old0 : ∀ x ∈ targets .run (g :: rest), Came (R.source src) (m0 :: before) x := by
          intro x mem
          rw [← frames, ← mode] at mem
          exact came_later (old z zmem x mem)
        have own : g ∈ z.frames := by
          rw [frames]
          exact List.mem_cons_self
        have leads : Leads (R.code src) (R.source src) g := by
          intro ctl ends
          obtain ⟨_, _, _, _, ran⟩ := id ends
          have source := SiteCode.has_of_ran h.contexts.sites (ready_plain h0 ready) ran
          exact (ready_leads h0 covered described0 ready source
            (old0 _ (mem_targets List.mem_cons_self)).1).1 ctl ends
        rcases moved with ⟨move, _⟩ | born
        · rw [frames, mode] at move
          refine move_came move leads ⟨m0, before, g, List.suffix_refl _, ?_, rfl⟩ old0 x there
          rw [show g.act.1 = z.id from ExitHistory.frame_ids reach0 live0 zmem g own, zid]
          exact ready
        · rw [frames] at born
          exact born_came born leads x there
      · have none_ : ∀ {g rest}, z.frames = g :: rest → ¬ (m0.ended = none ∧ z.pending = [] ∧ z.mode = .run) :=
          fun frames ⟨l, p, r⟩ => hr ⟨_, _, frames, l, z, hz, going, p, r, _, frames⟩
        rcases moved with ⟨move, _⟩ | ⟨_, _, _, _, frames, _, _, fresh, _⟩
        rotate_left
        · exact (none_ frames fresh).elim
        by_cases run : z.mode = .run
        rotate_left
        · exact came_later (old z zmem x (wait_targets move run x there))
        cases frames : z.frames with
        | nil =>
          rw [frames, run] at move
          have empty : y.frames = [] := by
            generalize y.frames = gs at move
            generalize y.mode = md at move
            cases move <;> rfl
          rw [empty] at there
          cases there
        | cons g rest =>
          obtain ⟨X, here, mode', frames', _⟩ :=
            own_step (R := (w.realized src env entryStart received).run) reach0 h0.owned.2 hz run frames
              (fun r => hr ⟨g, rest, frames, r⟩) step
          obtain ⟨k, kmem, kact⟩ := targets_frame there
          have yid : y.id = t := by
            rw [← ExitHistory.frame_ids reach live mem k kmem]
            rcases move_acts move k kmem with ⟨f, fmem, same⟩ | fresh
            · rw [← same, ExitHistory.frame_ids reach0 live0 zmem f fmem, zid]
            · exact (none_ frames fresh).elim
          obtain rfl := Option.some.inj
            ((strand_listed (R := w.realized src env entryStart received) (Realized.run_at.mp reach.2.2.1) mem yid).symm.trans here)
          refine came_later (old z zmem x ?_)
          rw [run, frames]
          rw [mode', frames'] at there
          exact there

end Execution

end DescribeProof.Began

end Kernel
