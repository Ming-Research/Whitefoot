module

public import Whitefoot.ConcurrencyProof.HeldApart
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.OwnProofs.Strands
public import Whitefoot.OwnProofs.Interface
public import Whitefoot.OwnProofs.HostCalls

/-!
# The objects strands hold are disjoint (#1584)

Two of the three parts of `AtomicStackHolds` (`OwnProofs/ExitStacks.lean`)
concern only the strands of a machine and what they hold: a strand waiting at
an atomic statement's begin holds nothing (`atomicModeHoldsNothing`), and no
object is held by two strands (`holdingsDisjoint`).

The second is `heldApart` (`ConcurrencyProof/HeldApart.lean`), which holds of
every execution. The first reads the shape of the strands of a machine a
realized run reaches (`StrandsShape`), whose induction also carries that a
frame of a strand is the strand's own, its activation and its origin
(`FramesOwn`): a call begins an activation of the origin of its frame, and a
start begins the started strand's first activation in its own identity. A step
of the induction has the cases of `step_shape`, which `controlMatches`
restricts to the controls a realized step ends with (`ControlStays`).
-/

@[expose] public section


namespace Kernel
namespace Strands

variable {Ty : Type} [DecidableEq Ty] {P : Type} {ord : ActOrder}

/-! ## The invariant -/

/-- A frame belongs to strand `i`: that strand runs its activation and its
origin. -/
def OwnFrame (ord : ActOrder) (i : StrandId) (g : Frame P) : Prop := ord.home g.act.1 = i ∧ ord.home g.origin = i

/-- Every frame of every strand belongs to the strand. -/
def FramesOwn (ord : ActOrder) (xs : List (Strand P)) : Prop :=
  ∀ y ∈ xs, ∀ g ∈ y.frames, OwnFrame ord y.id g

theorem mem_setL {xs : List (Strand P)} {st x : Strand P} (h : x ∈ setL xs st) :
    (x = st ∧ ∃ y ∈ xs, y.id = st.id) ∨ (x ∈ xs ∧ x.id ≠ st.id) := by
  unfold setL at h
  obtain ⟨y, hy, hx⟩ := List.mem_map.mp h
  have hx' : (if y.id == st.id then st else y) = x := hx
  by_cases he : y.id = st.id
  · have hb : (y.id == st.id) = true := by simp [he]
    rw [ite_eq_left hb] at hx'
    exact .inl ⟨hx'.symm, y, hy, he⟩
  · have hb : ¬ (y.id == st.id) = true := by simp [he]
    rw [ite_eq_right hb] at hx'
    subst hx'
    exact .inr ⟨hy, he⟩

/-- The last of a strand's frames runs an activation of the strand's own
identity: the one a start began, or the entry's. -/
def Rooted (i : StrandId) (fs : List (Frame P)) : Prop := ∀ g, fs.getLast? = some g → g.act.1 = i

/-- What a step keeps of the frames of strand `i`: each belongs to it, and the
last runs an activation of its own identity. -/
def Own (ord : ActOrder) (i : StrandId) (fs : List (Frame P)) : Prop := (∀ g ∈ fs, OwnFrame ord i g) ∧ Rooted i fs

/-- `Own` of every strand. -/
def FramesKept (ord : ActOrder) (xs : List (Strand P)) : Prop := ∀ y ∈ xs, Own ord y.id y.frames

theorem FramesKept.own {xs : List (Strand P)} (h : FramesKept ord xs) : FramesOwn ord xs := fun y hy => (h y hy).1

theorem Own.nil {i : StrandId} : Own ord i ([] : List (Frame P)) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Own.tail {i : StrandId} {f : Frame P} {fs : List (Frame P)} (h : Own ord i (f :: fs)) : Own ord i fs := by
  refine ⟨fun g hg => h.1 g (List.mem_cons_of_mem _ hg), fun g hg => h.2 g ?_⟩
  cases fs with
  | nil => cases hg
  | cons a rest => rw [List.getLast?_cons_cons]; exact hg

/-- A frame begun above another. -/
theorem Own.push {i : StrandId} {f g : Frame P} {fs : List (Frame P)} (own : OwnFrame ord i f)
    (h : Own ord i (g :: fs)) : Own ord i (f :: g :: fs) := by
  refine ⟨fun x hx => ?_, fun x hx => h.2 x (by rwa [List.getLast?_cons_cons] at hx)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact own
  · exact h.1 x hx

/-- A self-tail transfer replaces the top frame without changing the
origin of its activation, including when it is the strand's only frame. -/
theorem Own.replace {i : StrandId} {f g : Frame P} {fs : List (Frame P)} (h : Own ord i (f :: fs))
    (own : OwnFrame ord i g) (same : g.act.1 = f.act.1) : Own ord i (g :: fs) := by
  cases fs with
  | cons _ _ => exact .push own h.tail
  | nil =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [List.mem_singleton.mp hk]
      exact own
    · obtain rfl : g = k := by simpa using hk
      exact same.trans (h.2 f rfl)

/-- The first frame goes on in an origin the strand runs. -/
theorem Own.head {i : StrandId} {f f' : Frame P} {callers : List (Frame P)} (h : Own ord i (f :: callers))
    (hact : f'.act = f.act) (horig : ord.home f'.origin = i) : Own ord i (f' :: callers) := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨by rw [hact]; exact (h.1 f List.mem_cons_self).1, horig⟩
    · exact h.1 g (List.mem_cons_of_mem _ hg)
  · cases callers with
    | nil =>
      obtain rfl : f' = g := by simpa using hg
      rw [hact]
      exact h.2 f rfl
    | cons a rest =>
      rw [List.getLast?_cons_cons] at hg
      exact h.2 g (by rw [List.getLast?_cons_cons]; exact hg)

/-- Replacing a strand by one of its identity whose frames belong to it. -/
theorem FramesKept.set {xs : List (Strand P)} {st st' : Strand P} (h : FramesKept ord xs)
    (hid : st'.id = st.id) (hfr : Own ord st.id st'.frames) : FramesKept ord (setL xs st') := by
  intro y hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', _⟩
  · rw [hid]
    exact hfr
  · exact h y hy'

/-- Appending a strand whose frames belong to it. -/
theorem FramesKept.append {xs : List (Strand P)} {c : Strand P} (h : FramesKept ord xs)
    (hfr : Own ord c.id c.frames) : FramesKept ord (xs ++ [c]) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · obtain rfl := List.mem_singleton.mp hy
    exact hfr

theorem FramesKept.of_strands {m m' : Machine P} (h : m'.strands = m.strands)
    (hi : FramesKept ord m.strands) : FramesKept ord m'.strands := by
  rw [h]
  exact hi

/-- The frames of a strand with the head re-pointed or re-counted but not
re-activated still belong to it. -/
theorem own_head {i : StrandId} {f f' : Frame P} {callers : List (Frame P)}
    (h : Own ord i (f :: callers)) (hact : f'.act = f.act) (horig : f'.origin = f.origin) :
    Own ord i (f' :: callers) :=
  h.head hact (by rw [horig]; exact (h.1 f List.mem_cons_self).2)

/-- The one frame of the start belongs to its one strand. -/
theorem start_framesKept {C : Type} [Code C P] {c : C}
    (root : ∀ x ∈ (Machine.start c : Machine P).strands, ord.home x.id = x.id) :
    FramesKept ord (Machine.start c : Machine P).strands := by
  intro y hy
  have own := root y hy
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
  subst hy
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · obtain rfl := List.mem_singleton.mp hg
    exact ⟨own, own⟩
  · cases hg
    rfl

/-- A strand another replaces keeps its identity, so it runs its own origin
where the strands after the replacement do. -/
theorem home_of_set {home : StrandId → StrandId} {xs : List (Strand P)} {st x : Strand P}
    (all : ∀ y ∈ setL xs st, home y.id = y.id) (h : x ∈ xs) : home x.id = x.id := by
  have fixed := all (if x.id == st.id then st else x) (List.mem_map.mpr ⟨x, h, rfl⟩)
  by_cases same : x.id = st.id
  · rw [ite_eq_left (by simp [same])] at fixed
    rw [same]
    exact fixed
  · rwa [ite_eq_right (by simp [same])] at fixed

/-- The strand a start adds runs its own origin where the strands after the
start do. -/
theorem started_home {home : StrandId → StrandId} {env : Env} {m n : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {entry next : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} {accs : List Access} {eff e : List Effect}
    (hc : applyControl env m st f callers (.start entry args dest next walk) accs eff = .next n e)
    (all : ∀ y ∈ n.strands, home y.id = y.id) :
    home (f.origin ++ [(m.counts f.origin).started]) = f.origin ++ [(m.counts f.origin).started] := by
  obtain ⟨S, strands, id, _⟩ := start_strands hc
  rw [strands] at all
  have fixed := home_of_set all (List.mem_append_right _ List.mem_cons_self)
  rwa [id] at fixed

/-! ## A step at an atomic statement keeps the strand's frames -/

/-- A step of a strand waiting at an atomic statement keeps the strand's
frames, or acquires the objects and runs rows at the
statement's next point. -/
theorem atomic_frames {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ st'.id = st.id ∧
      (st'.frames = st.frames ∨ st'.frames = { g with point := next } :: rest) := by
  obtain ⟨t, set, hid, _, _, _, _, _, outcome⟩ := atomic_strands hend hs hc hx hp hm hfr h
  exact ⟨t, set, hid, outcome.imp (fun h => h.2.1) (fun h => h.2.2)⟩

theorem Own.restore {i : StrandId} {fs gs : List (Frame P)} (h : Own ord i fs)
    (acts : fs.map Frame.act = gs.map Frame.act)
    (origins : fs.map Frame.origin = gs.map Frame.origin) : Own ord i gs := by
  constructor
  · intro g hg
    have ha : g.act ∈ fs.map Frame.act := by rw [acts]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
    have ho : g.origin ∈ fs.map Frame.origin := by rw [origins]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
    obtain ⟨f, hf, eq⟩ := List.mem_map.mp ha
    obtain ⟨p, hp, same⟩ := List.mem_map.mp ho
    unfold OwnFrame
    rw [← eq, ← same]
    exact ⟨(h.1 f hf).1, (h.1 p hp).2⟩
  · intro g hg
    have last := congrArg List.getLast? acts
    rw [List.getLast?_map, List.getLast?_map, hg] at last
    cases e : fs.getLast? with
    | none => rw [e] at last; cases last
    | some f =>
      rw [e] at last
      have eq : f.act = g.act := Option.some.inj last
      rw [← eq]
      exact h.2 f e

theorem FramesKept.returned {xs ys : List (Strand P)} {st : Strand P}
    (inv : FramesKept ord xs) (own : Own ord st.id st.frames)
    (resume : Resumes xs st ys) : FramesKept ord ys := by
  cases resume with
  | ordinary => exact inv.set (st := st) rfl own
  | success a active => exact inv.set (st := st) rfl own
  | retry a active acts origins privateOnly states turn _ _ =>
    have kept : FramesKept ord (xs.filter fun t => !a.child t.id) :=
      fun t ht => inv t (List.mem_filter.mp ht).1
    exact kept.set (st := st) rfl (own.restore acts origins)

/-! ## Every step keeps the invariant -/

/-- A step of any strand from a machine a realized run reaches keeps each
strand's frames its own. -/
theorem step_framesKept {Ty : Type} [DecidableEq Ty] {C : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    {m m' : Machine P} {s : StrandId} (hrm : R.At m)
    (hsh : StrandsShape R.tc R.prog R.nodeOf m) (hinv : FramesKept R.order m.strands)
    (homes : ∀ x ∈ m'.strands, R.order.home x.id = x.id)
    (hstep : stepBy R.code R.env m s = some m')
    (here : R.At m → on m := by realized_here) : FramesKept R.order m'.strands := by
  obtain ⟨m₂, e, hss⟩ := stepBy_next hstep
  have hm' : m' = commit m₂ e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  subst hm'
  apply FramesKept.of_strands (m := m₂) rfl
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hshape := hsh.2.2 st hmem
  have hF : Own R.order st.id st.frames := hinv st hmem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        rw [setStrand_strands, release_strands hr]
        exact hinv.set (st := st) rfl hF
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        rw [setStrand_strands, endOfLife_strands hr]
        exact hinv.set (st := st) rfl hF
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        simp only [setStrand_strands, Machine.dropActivation, Machine.dropActivations,
          Machine.emit_strands]
        exact hinv.set (st := st) rfl hF
  | nil =>
    rcases hshape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have hrun : R.Running m s st f := ⟨⟨hrm, hrm.busy_row hex, hrm.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have admitted := admitted_control hreal hrun hex
          have hFf : Own R.order st.id (f :: callers) := by rw [← hfr]; exact hF
          have hf := hFf.1 f List.mem_cons_self
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, pendingWindows, hM1s, hM1c, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
                ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl, hss⟩
          cases ctl with
          | goto n =>
            have h2 := goto_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | scopeExit es rs n =>
            obtain ⟨ps, h2⟩ := scopeExit_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | call entry args dests resume =>
            have h2 := call_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl
              (.push ⟨hf.2, hf.2⟩ (own_head (f' := { f with point := resume }) hFf rfl rfl))
          | tail entry args rel =>
            rw [tail_strands hss, hM1s]
            have same : f.origin = f.act.1 :=
              hrm.1.1.2.2 m hrm.2 hrun.1.2.2 hend s st hs hp hmode f callers hfr
                (hf.2.trans hf.1.symm) _ _ _ _ _ hex
            exact hinv.set (st := st) rfl (hFf.replace ⟨hf.2, hf.2⟩ same)
          | ret r =>
            rcases ret_strands hss with h2 | ⟨hcn, res, hres, h2⟩ | ⟨_, unbound, _, h2⟩ | ⟨g, rest, hcn, h2⟩
            · rw [h2, hM1s]
              exact hinv
            · rw [h2, hM1s]
              exact hinv.set (st := st) rfl .nil
            · rw [h2, hM1s]
              exact hinv.set (st := st) rfl .nil
            · subst hcn
              rw [hM1s] at h2
              exact FramesKept.returned hinv (resume := h2) hFf.tail
          | create kind w v dest n =>
            have h2 := ctlCreate_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | start entry args dest n walk =>
            obtain ⟨S, h2, hSid, hSfr, hSres, hSmode, hScomp, hSresult, hSred, hSwit, hShold⟩ :=
              start_strands hss
            rw [hM1s] at h2
            rw [h2]
            have hSown : Own R.order S.id S.frames := by
              have own : R.order.home S.id = S.id := by
                rw [hSid]
                exact started_home hss homes
              rw [hSfr]
              rw [hSid] at own ⊢
              refine ⟨fun g hg => ?_, fun g hg => ?_⟩
              · obtain rfl := List.mem_singleton.mp hg
                exact ⟨own, own⟩
              · cases hg
                rfl
            exact (hinv.append hSown).set (st := st) rfl (own_head hFf rfl rfl)
          | join n =>
            have h2 := join_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | joinOne dest n =>
            obtain ⟨i, y, hi, hy, hyr, h2⟩ := joinOne_strands hss
            rw [hM1s] at h2
            rw [h2]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | share o dest n =>
            have h2 := ctlShare_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | close handle dest n =>
            obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | atomicBegin o hd n =>
            obtain ⟨hh0, h2⟩ := ctlAtomicBegin_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl hFf
          | atomicEnd n =>
            obtain ⟨ps, h2⟩ := ctlAtomicEnd_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | input dest n =>
            rw [ctlInput_strands hss, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | host name args waits dest writes n =>
            obtain ⟨mode, h2, _⟩ := ctlHost_strands hss
            rw [h2, hM1s]
            exact hinv.set (st := st) rfl (own_head hFf rfl rfl)
          | endExecution name args status dest =>
            rw [ctlEnd_strands hss, hM1s]
            exact hinv
          | _ => simp [Control.realizable, Control.concurrent] at admitted
    · obtain ⟨st', h2, hid, hres, hred, hwit, hhold, hcp, hrs, hmd, hfr'⟩ :=
        joining_strands hend hs hcomp hexh hp hmode hfr hss
      rw [h2]
      have hFg : Own R.order st.id (g :: rest) := by rw [← hfr]; exact hF
      exact hinv.set hid (by rw [hfr']; exact own_head hFg rfl rfl)
    · obtain ⟨st', h2, hid, hcase⟩ := atomic_frames hend hs hcomp hexh hp hmode hfr hss
      rw [h2]
      have hFg : Own R.order st.id (g :: rest) := by rw [← hfr]; exact hF
      rcases hcase with hf' | hf'
      · exact hinv.set hid (by rw [hf']; exact hF)
      · exact hinv.set hid (by rw [hf']; exact own_head hFg rfl rfl)
    · rw [resumed_strands hend hs hcomp hexh hp hfr hmode hss]
      exact hinv.set (st := st) rfl hF

end Strands

/-- A shift leaves its frame in an origin its strand runs. -/
theorem SeqRun.Shift.home {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
    (sh : R.Shift m s m') (own : R.order.home sh.f.origin = s) : R.order.home sh.origin = s := by
  have shifts := sh.shifts
  generalize sh.origin = origin at shifts ⊢
  generalize sh.base = base at shifts
  cases shifts with
  | turn _ home _ _ _ _ => exact home
  | note _ => exact own
  | begins _ _ _ _ _ _ _ _ => exact own
  | retires _ _ _ _ _ _ => exact own

open Strands in
/-- Every machine a realized run reaches has the shape of its strands, and
each strand's frames are its own, the last in an activation of its identity. -/
theorem reached_kept {Ty : Type} [DecidableEq Ty] {C P : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over) {m : Machine P}
    (hr : R.At m)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
    StrandsShape R.tc R.prog R.nodeOf m ∧ FramesKept R.order m.strands := by
  refine hr.invariant_past (on := on) (fun m => StrandsShape R.tc R.prog R.nodeOf m ∧ FramesKept R.order m.strands)
    ⟨start_shape hreal, start_framesKept fun _ => hr.start.home⟩ ?_ past
  intro m₁ m₂ src hrm here _ hq goes
  cases hrm.steps goes with
  | shift sh =>
    have mem : sh.st ∈ m₁.strands := List.mem_of_find?_eq_some sh.found
    have own := hq.2 _ mem
    rw [sh.frames] at own
    refine ⟨shift_shape hrm.idles hq.1 sh, ?_⟩
    rw [sh.strands]
    refine hq.2.set (st := sh.st) rfl (own.head rfl ?_)
    have id : sh.st.id = _ := StepWalk.found_id sh.found
    rw [id]
    exact sh.home ((own.1 _ List.mem_cons_self).2.trans id)
  | honest hstep => ?_
  cases src with
  | strand s =>
    have hs : stepBy R.code R.env m₁ s = some m₂ := hstep
    exact ⟨step_shape hreal hrm hq.1 hs here, step_framesKept hreal hrm hq.1 hq.2 (fun _ => (hrm.tail goes).home) hs here⟩
  | host s =>
    obtain ⟨st, k, dest, writes, next, _, _, mem, _, _, _, eq⟩ := HostCalls.produced_strands hstep
    refine ⟨StrandsShape.produce hq.1 hstep, ?_⟩
    rw [eq]
    exact hq.2.set (st := st) rfl (hq.2 st mem)
  | terminate =>
    obtain ⟨_, _, _, hs, _⟩ := stepAt_terminate hstep
    exact ⟨StrandsShape.of_strands hs hq.1, by rw [hs]; exact hq.2⟩

open Strands in
/-- Every machine a realized run reaches has the shape of its strands, and
each strand's frames are its own. -/
theorem reached_inv1 {Ty : Type} [DecidableEq Ty] {C P : Type} [Code C P] {R : SeqRun C P Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over) {m : Machine P}
    (hr : R.At m)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
    StrandsShape R.tc R.prog R.nodeOf m ∧ FramesOwn R.order m.strands :=
  ⟨(reached_kept hreal hr past).1, (reached_kept hreal hr past).2.own⟩

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

open Strands in
omit [DecidableEq Ty] in
/-- A strand a join waits for runs its own origin. -/
theorem Strands.Joining.home {m : Machine P} {g : Frame P} {ids : List StrandId} {next : P}
    (h : Joining R.tc R.prog R.nodeOf m.strands g ids next) (here : R.At m) : ∀ i ∈ ids, R.order.home i = i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, each⟩ := h
  intro i hi
  obtain ⟨y, found, _⟩ := each i hi
  obtain ⟨mem, id⟩ := strandAt_some found
  rw [← id]
  exact here.home mem

omit [DecidableEq Ty] in
/-- The activation of a frame is one the counts have numbered. -/
theorem SeqRun.At.allocated {m : Machine P} (h : R.At m) {x : Strand P} (mem : x ∈ m.strands) {f : Frame P}
    (hf : f ∈ x.frames) : FrameStep.Allocated m f.act :=
  h.inv.acts _ (h.frameLive (strand?_of_nodup h.strandIds_nodup mem) hf)

omit [Code C P] [DecidableEq Ty] in
open Strands in
/-- A strand after a shift is the one shifted, or one before of another id. -/
theorem SeqRun.Shift.mem {m m' : Machine P} {s : StrandId} (sh : R.Shift m s m') {y : Strand P}
    (hy : y ∈ m'.strands) :
    y = SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin ∨ (y ∈ m.strands ∧ y.id ≠ s) := by
  rw [sh.strands, setStrand_strands] at hy
  rcases HostCalls.mem_setL hy with eq | ⟨old, ne⟩
  · exact .inl eq
  · exact .inr ⟨old, fun e => ne (e.trans (StepWalk.found_id (m := m) sh.found).symm)⟩

omit [DecidableEq Ty] in
/-- A shift leaves the bindings of the activations frames run. -/
theorem SeqRun.Shift.bindings {m m' : Machine P} {s : StrandId} (sh : R.Shift m s m') (here : R.At m)
    {y : Strand P} (mem : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames) (x : String) :
    m'.store.root? (.binding g.act x) = m.store.root? (.binding g.act x) :=
  sh.root fun _ changes _ e => sh.unframed changes mem hg (here.allocated mem hg) (Root.binding.inj e).1

open Strands in
/-- A strand waiting at an atomic statement's begin holds no object. -/
theorem atomicModeHoldsNothing {now : Prop} {m : Machine P} {K : Machine P → Prop} (hr : R.ReachedOver now K m) {st : Strand P} (hst : st ∈ m.strands)
    {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (hm : st.mode = .atomic o h seen next) : st.holding = [] := by
  have hshape := ((reached_inv1 hr.1 hr.2.2.1).1.2.2 st hst).mode
  rcases hshape with h0 | ⟨g, rest, ids, next', hfr, h0, _⟩ |
      ⟨g, rest, o', hd, seen', next', hfr, h0, hh0, _⟩ | ⟨_, _, _, _, _, _, _, h0⟩
  · rw [hm] at h0
    cases h0
  · rw [hm] at h0
    cases h0
  · exact hh0
  · rw [hm] at h0
    cases h0

open Strands in
/-- The objects held by two strands of different identities are disjoint. -/
theorem holdingsDisjoint {now : Prop} {m : Machine P} {K : Machine P → Prop} (hr : R.ReachedOver now K m) {s t : StrandId} {st other : Strand P}
    (hne : t ≠ s) (hs : m.strand? s = some st) (ht : m.strand? t = some other) :
    ∀ o ∈ st.holding, o ∉ other.holding := by
  have h1 := strandAt_some (xs := m.strands) hs
  have h2 := strandAt_some (xs := m.strands) ht
  exact hr.2.2.1.heldApart st h1.1 other h2.1 (by rw [h1.2, h2.2]; exact fun e => hne e.symm)

end

end Kernel
