import Whitefoot.OwnProofs.Strands
import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.HostCalls

/-!
# The objects strands hold are disjoint (#1584)

Two of the three parts of `AtomicStackHolds` (`OwnProofs/ExitStacks.lean`)
concern only the strands of a machine and what they hold: a strand waiting at
an atomic statement's begin holds nothing (`atomicModeHoldsNothing`), and no
object is held by two strands (`holdingsDisjoint`).

The proof is one induction over `reaches_invariant` on two facts about the
strands of every machine a realized run reaches (`Inv1`). The objects held by
two strands of different identities are disjoint (`Excl`): only the step that
takes an atomic statement's effect gives a strand an object, and it takes the
step only where no other strand holds that object (`atomicStep`); the end of a
statement gives the strand none, and a started strand holds none. A frame of a
strand is of the strand's identity, its activation and its origin (`FramesOwn`):
a call begins an activation of the origin of its frame, and a start begins the
started strand's first activation in its own identity. A step of the induction
has the cases of `step_shape`, which `controlMatches` restricts to the
controls a realized step ends with (`ControlStays`).
-/

namespace Kernel
namespace Strands

variable {Ty : Type} [DecidableEq Ty] {P : Type}

/-! ## The invariant -/

/-- The objects held by two strands of different identities are disjoint. -/
def Excl (xs : List (Strand P)) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.id ≠ b.id → ∀ o ∈ a.holding, o ∉ b.holding

/-- A frame belongs to strand `i`: its activation and its origin are the
strand's identity. -/
def OwnFrame (i : StrandId) (g : Frame P) : Prop := g.act.1 = i ∧ g.origin = i

/-- Every frame of every strand belongs to the strand. -/
def FramesOwn (xs : List (Strand P)) : Prop :=
  ∀ y ∈ xs, ∀ g ∈ y.frames, OwnFrame y.id g

/-- Both facts. -/
def Inv1 (xs : List (Strand P)) : Prop := Excl xs ∧ FramesOwn xs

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

/-- Replacing a strand by one of its identity whose objects no other strand
holds and whose frames belong to it. -/
theorem Inv1.setWith {xs : List (Strand P)} {st st' : Strand P} (h : Inv1 xs) (hid : st'.id = st.id)
    (hnew : ∀ o ∈ st'.holding, ∀ y ∈ xs, y.id ≠ st.id → o ∉ y.holding)
    (hfr : ∀ g ∈ st'.frames, OwnFrame st.id g) : Inv1 (setL xs st') := by
  obtain ⟨hx, hf⟩ := h
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab o ho
    rcases mem_setL ha with ⟨hax, _⟩ | ⟨ha', hna⟩
    · rcases mem_setL hb with ⟨hbx, _⟩ | ⟨hb', hnb⟩
      · exact absurd (by rw [hax, hbx]) hab
      · rw [hax] at ho
        exact hnew o ho b hb' (by rw [← hid]; exact hnb)
    · rcases mem_setL hb with ⟨hbx, _⟩ | ⟨hb', hnb⟩
      · intro hob
        rw [hbx] at hob
        exact hnew o hob a ha' (by rw [← hid]; exact hna) ho
      · exact hx a ha' b hb' hab o ho
  · intro y hy g hg
    rcases mem_setL hy with ⟨hyx, _⟩ | ⟨hy', _⟩
    · have hg' : g ∈ st'.frames := by rw [← hyx]; exact hg
      have := hfr g hg'
      rw [hyx, hid]
      exact this
    · exact hf y hy' g hg

/-- Replacing a strand by one of its identity that holds no object or the
objects it held, whose frames belong to it. -/
theorem Inv1.set {xs : List (Strand P)} {st st' : Strand P} (h : Inv1 xs) (hst : st ∈ xs)
    (hid : st'.id = st.id) (hhold : st'.holding = [] ∨ st'.holding = st.holding)
    (hfr : ∀ g ∈ st'.frames, OwnFrame st.id g) : Inv1 (setL xs st') := by
  refine h.setWith hid ?_ hfr
  intro o ho y hy hne
  rcases hhold with hh | hh
  · rw [hh] at ho
    simp at ho
  · rw [hh] at ho
    exact h.1 st hst y hy (Ne.symm hne) o ho

/-- Appending a strand that holds no object, whose frames belong to it. -/
theorem Inv1.append {xs : List (Strand P)} {c : Strand P} (h : Inv1 xs) (hc : c.holding = [])
    (hfr : ∀ g ∈ c.frames, OwnFrame c.id g) : Inv1 (xs ++ [c]) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab o ho
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp hb with hb | hb
      · exact h.1 a ha b hb hab o ho
      · have hbc := List.mem_singleton.mp hb
        rw [hbc, hc]
        simp
    · have hac := List.mem_singleton.mp ha
      rw [hac, hc] at ho
      simp at ho
  · intro y hy g hg
    rcases List.mem_append.mp hy with hy | hy
    · exact h.2 y hy g hg
    · have hyc := List.mem_singleton.mp hy
      subst hyc
      exact hfr g hg

theorem Inv1.of_strands {m m' : Machine P} (h : m'.strands = m.strands) (hi : Inv1 m.strands) :
    Inv1 m'.strands := by
  rw [h]
  exact hi

/-- The frames of a strand with the head re-pointed or re-counted but not
re-activated still belong to it. -/
theorem own_head {i : StrandId} {f f' : Frame P} {callers : List (Frame P)}
    (h : ∀ g ∈ f :: callers, OwnFrame i g) (hact : f'.act = f.act) (horig : f'.origin = f.origin) :
    ∀ g ∈ f' :: callers, OwnFrame i g := by
  intro g hg
  rcases List.mem_cons.mp hg with hgf | hg
  · have hf := h f List.mem_cons_self
    rw [hgf]
    exact ⟨by rw [hact]; exact hf.1, by rw [horig]; exact hf.2⟩
  · exact h g (List.mem_cons_of_mem _ hg)

/-- The start holds no object and its one frame belongs to its one strand. -/
theorem start_inv1 {C : Type} [Code C P] {c : C} : Inv1 (Machine.start c : Machine P).strands := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Machine.start, List.mem_singleton] at ha hb
    rw [ha, hb] at hab
    exact absurd rfl hab
  · intro y hy g hg
    simp only [Machine.start, List.mem_singleton] at hy
    subst hy
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨rfl, rfl⟩

/-! ## An atomic statement takes effect where no other strand holds its object -/

/-- A step of a strand waiting at an atomic statement reads a word of its
guard or tries the guard again, waiting still, or takes effect: it then holds
the statement's object, which no other strand holds, and runs rows at the
statement's next point. -/
theorem atomic_take {C : Type} [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ st'.id = st.id ∧
      ((st'.holding = st.holding ∧ st'.frames = st.frames) ∨
        (st'.holding = [o] ∧ st'.frames = { g with point := next } :: rest ∧
          ∀ y ∈ m.strands, y.id ≠ st.id → o ∉ y.holding)) := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact pick (Machine.emit_strands _ _ _) ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · cases h
  · split at h
    · cases h
    · rename_i hany
      have hnot : ∀ y ∈ m.strands, y.id ≠ st.id → o ∉ y.holding := by
        intro y hy hne ho
        exact hany (List.any_eq_true.mpr ⟨y, hy, by simp [hne, ho]⟩)
      split at h
      · cases h
      · cases h
        refine pick (Machine.emit_strands _ _ _) ?_
        refine ⟨?_, .inr ⟨?_, ?_, hnot⟩⟩ <;> simp [Strand.goto, hfr]
      · split at h
        · cases h
          exact pick rfl ⟨rfl, .inl ⟨rfl, rfl⟩⟩
        · cases h

/-! ## Every step keeps the invariant -/

/-- A step of any strand from a machine a realized run reaches keeps the
objects strands hold disjoint and each strand's frames its own. -/
theorem step_inv1 {C : Type} [Code C P] {c : C} {env : Env} {pr : Nat → Nat → Query Ty → Bool}
    {tc : TypeCells Ty} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} (hreal : RealizesProgram c env tc pr prog nodeOf val)
    {m m' : Machine P} {s : StrandId} (hrm : Reaches c env (Machine.start c) m)
    (hsh : StrandsShape tc prog nodeOf m) (hinv : Inv1 m.strands) (hstep : stepBy c env m s = some m') :
    Inv1 m'.strands := by
  obtain ⟨m₂, e, hss⟩ := stepBy_next hstep
  have hm' : m' = commit m₂ e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  subst hm'
  apply Inv1.of_strands (m := m₂) rfl
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hshape := hsh.2.2 st hmem
  have hF : ∀ g ∈ st.frames, OwnFrame st.id g := hinv.2 st hmem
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
        exact hinv.set hmem rfl (.inr rfl) hF
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        rw [setStrand_strands, endOfLife_strands hr]
        exact hinv.set hmem rfl (.inr rfl) hF
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        simp only [setStrand_strands, Machine.dropActivation, Machine.dropActivations,
          Machine.emit_strands]
        exact hinv.set hmem rfl (.inr rfl) hF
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
        have hrun : RunningFrame c env m s st f := ⟨hrm, hend, hs, hp, hmode, callers, hfr⟩
        obtain ⟨fn, j, hfn, hrz⟩ := realizes_at hreal hrun
        have hFf : ∀ g ∈ f :: callers, OwnFrame st.id g := by rw [← hfr]; exact hF
        have hf := hFf f List.mem_cons_self
        cases hex : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          rw [hex] at hrz
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
                ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl, hss⟩
          obtain ⟨cx, st0, node, hat, hacts, hleaves⟩ := stepRealizes_ok hrz
          obtain ⟨b, hb, _, hnd, rfl⟩ := nodeAt?_some hat
          unfold stepActs at hacts
          simp only [Bool.and_eq_true] at hacts
          have hcm := hacts.2
          have hct : callsTyped tc prog = true := hreal.2.2.2.1
          have typed : ∀ f' k, node.evs.getLast? = some (.transfer f' k) → f' = fn := by
            intro f' k hl
            have hty := (callsTyped_at hct hb (List.mem_of_getElem? hnd) (Ev.mem_of_getLast? hl)).1
            simp only [evTyped, Bool.and_eq_true, beq_iff_eq] at hty
            exact hty.1
          have stays := controlMatches_stays hnd typed hcm
          cases ctl with
          | goto n =>
            have h2 := goto_strands hss
            rw [h2, hM1s]
            exact hinv.set hmem rfl (.inr rfl) (own_head hFf rfl rfl)
          | scopeExit es rs n =>
            obtain ⟨ps, h2⟩ := scopeExit_strands hss
            rw [h2, hM1s]
            exact hinv.set hmem rfl (.inr rfl) (own_head hFf rfl rfl)
          | call entry args dests resume =>
            have h2 := call_strands hss
            rw [h2, hM1s]
            refine hinv.set hmem rfl (.inr rfl) ?_
            intro g hg
            rcases List.mem_cons.mp hg with hgn | hg
            · rw [hgn]
              exact ⟨hf.2, hf.2⟩
            · exact own_head (f' := { f with point := resume }) hFf rfl rfl g hg
          | ret r =>
            rcases ret_strands hss with h2 | ⟨hcn, res, hres, h2⟩ | ⟨_, unbound, _, h2⟩ | ⟨g, rest, hcn, h2⟩
            · rw [h2, hM1s]
              exact hinv
            · rw [h2, hM1s]
              exact hinv.set hmem rfl (.inr rfl) (fun g hg => by simp at hg)
            · rw [h2, hM1s]
              exact hinv.set hmem rfl (.inr rfl) (fun g hg => by simp at hg)
            · subst hcn
              rw [h2, hM1s]
              refine hinv.set hmem rfl (.inr rfl) ?_
              intro g' hg'
              exact hF g' (by rw [hfr]; exact List.mem_cons_of_mem _ hg')
          | create kind w v dest n =>
            cases kind with
            | shared =>
              have h2 := ctlCreate_strands hss
              rw [h2, hM1s]
              exact hinv.set hmem rfl (.inr rfl) (own_head hFf rfl rfl)
            | _ => exact False.elim stays
          | start entry args dest n walk =>
            obtain ⟨S, h2, hSid, hSfr, hSres, hSmode, hScomp, hSresult, hSred, hSwit, hShold⟩ :=
              start_strands hss
            rw [hM1s] at h2
            rw [h2]
            have hSown : ∀ g ∈ S.frames, OwnFrame S.id g := by
              intro g hg
              rw [hSfr] at hg
              simp only [List.mem_singleton] at hg
              rw [hg]
              exact ⟨rfl, rfl⟩
            exact (hinv.append hShold hSown).set (List.mem_append_left _ hmem) rfl (.inr rfl)
              (own_head hFf rfl rfl)
          | join n =>
            have h2 := join_strands hss
            rw [h2, hM1s]
            exact hinv.set hmem rfl (.inr rfl) (own_head hFf rfl rfl)
          | joinOne dest n =>
            obtain ⟨i, y, hi, hy, hyr, h2⟩ := joinOne_strands hss
            rw [hM1s] at h2
            rw [h2]
            exact hinv.set hmem rfl (.inr rfl) (own_head hFf rfl rfl)
          | share o dest n =>
            have h2 := ctlShare_strands hss
            rw [h2, hM1s]
            exact hinv.set hmem rfl (.inr rfl) (own_head hFf rfl rfl)
          | atomicBegin o hd n =>
            obtain ⟨hh0, h2⟩ := ctlAtomicBegin_strands hss
            rw [h2, hM1s]
            exact hinv.set hmem rfl (.inr rfl) hFf
          | atomicEnd n =>
            obtain ⟨ps, h2⟩ := ctlAtomicEnd_strands hss
            rw [h2, hM1s]
            exact hinv.set hmem rfl (.inl rfl) (own_head hFf rfl rfl)
          | input dest n =>
            rw [ctlInput_strands hss, hM1s]
            exact hinv.set hmem rfl (.inr rfl) (own_head hFf rfl rfl)
          | host name args waits dest writes n =>
            obtain ⟨mode, h2, _⟩ := ctlHost_strands hss
            rw [h2, hM1s]
            exact hinv.set hmem rfl (.inr rfl) (own_head hFf rfl rfl)
          | endExecution name args status dest =>
            rw [ctlEnd_strands hss, hM1s]
            exact hinv
          | _ => exact False.elim stays
    · obtain ⟨st', h2, hid, hres, hred, hwit, hhold, hcp, hrs, hmd, hfr'⟩ :=
        joining_strands hend hs hcomp hexh hp hmode hfr hss
      rw [h2]
      have hFg : ∀ g' ∈ g :: rest, OwnFrame st.id g' := by rw [← hfr]; exact hF
      exact hinv.set hmem hid (.inr hhold) (by rw [hfr']; exact own_head hFg rfl rfl)
    · obtain ⟨st', h2, hid, hcase⟩ := atomic_take hend hs hcomp hexh hp hmode hfr hss
      rw [h2]
      have hFg : ∀ g' ∈ g :: rest, OwnFrame st.id g' := by rw [← hfr]; exact hF
      rcases hcase with ⟨hh, hf'⟩ | ⟨hh, hf', hnot⟩
      · exact hinv.set hmem hid (.inr hh) (by rw [hf']; exact hF)
      · refine hinv.setWith hid ?_ (by rw [hf']; exact own_head hFg rfl rfl)
        intro o' ho' y hy hne
        rw [hh] at ho'
        rw [List.mem_singleton.mp ho']
        exact hnot y hy hne
    · rw [resumed_strands hend hs hcomp hexh hp hfr hmode hss]
      exact hinv.set hmem rfl (.inr rfl) hF

end Strands

open Strands in
/-- Every machine a realized run reaches has the shape of its strands and the
objects they hold are disjoint, their frames their own (`Inv1`). -/
theorem reached_inv1 {Ty : Type} [DecidableEq Ty] {C P : Type} [Code C P] {c : C} {env : Env}
    {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Machine P → Frame P → Valuation}
    (hreal : RealizesProgram c env tc pr prog nodeOf val) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) :
    StrandsShape tc prog nodeOf m ∧ Inv1 m.strands := by
  refine reaches_invariant (fun m => StrandsShape tc prog nodeOf m ∧ Inv1 m.strands)
    ⟨start_shape hreal, start_inv1⟩ ?_ hr
  intro m₁ m₂ src hrm hq hstep
  cases src with
  | strand s =>
    have hs : stepBy c env m₁ s = some m₂ := hstep
    exact ⟨step_shape hreal hrm hq.1 hs, step_inv1 hreal hrm hq.1 hq.2 hs⟩
  | host s =>
    obtain ⟨st, k, dest, writes, next, _, _, mem, _, _, _, eq⟩ := HostCalls.produced_strands hstep
    refine ⟨StrandsShape.produce hq.1 hstep, ?_⟩
    rw [eq]
    exact hq.2.set mem rfl (.inr rfl) (hq.2.2 st mem)
  | terminate =>
    obtain ⟨_, _, _, hs, _⟩ := stepAt_terminate hstep
    exact ⟨StrandsShape.of_strands hs hq.1, by rw [hs]; exact hq.2⟩

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

open Strands in
/-- A strand waiting at an atomic statement's begin holds no object. -/
theorem atomicModeHoldsNothing {m : Machine P} (hr : R.Reached m) {st : Strand P} (hst : st ∈ m.strands)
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
theorem holdingsDisjoint {m : Machine P} (hr : R.Reached m) {s t : StrandId} {st other : Strand P}
    (hne : t ≠ s) (hs : m.strand? s = some st) (ht : m.strand? t = some other) :
    ∀ o ∈ st.holding, o ∉ other.holding := by
  have hinv := (reached_inv1 hr.1 hr.2.2.1).2
  have h1 := strandAt_some (xs := m.strands) hs
  have h2 := strandAt_some (xs := m.strands) ht
  exact hinv.1 st h1.1 other h2.1 (by rw [h1.2, h2.2]; exact fun e => hne e.symm)

end

end Kernel
