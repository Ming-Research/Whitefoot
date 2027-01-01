module

public import Whitefoot.LedgerAgreement
public import Whitefoot.MemberHomes
public import Whitefoot.SoloOffsets
public import Whitefoot.ConcurrencyProof.NewMembers

/-!
# A member's offsets from two launches that agree for it (PAR-1, PAR-2)

Two executions may launch a member from machines that differ only in what it
does not reach. Its run alone from either then reads the same offsets: the
machines agree along it (`AccessComparison.Meet.twins`), the activations its
statements read bindings in are among those that agree (`MemberHomes`), and so
do the ledgers (`Ledger.Agree.step`). So a visit from one launch is a visit
from the other, with the same offsets read and the same statement reached
(`AccessComparison.Meet.seen`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.VisitAgreement

open SoloAgreement MemberHomes CalleeRows

variable {c : Started SiteCode} {env : Env} {gone : ActId → Prop} {y : StrandId} {fn : String}
  {os : List SiteOffset} {seen : List (Option Nat)} {u v u' v' start start' : Machine SourcePt}
  {initial initial' L K : Kernel.Ledger} {g : Frame SourcePt}

/-- The activations the statement of the strand's first frame reads bindings in
are not among those in which the machines differ. -/
def Spares (gone : ActId → Prop) (y : StrandId) (u : Machine SourcePt) : Prop :=
  ∀ x g fs, u.strand? y = some x → x.frames = g :: fs → ∀ a, Reads g a → ¬ gone a

theorem held_same (A : SoloAgreement.Agree gone y u v) {a : ActId} (kept : ¬ gone a) (r : String) :
    v.store.get? (Place.binding a r) = u.store.get? (Place.binding a r) := by
  refine (A.reading (q := Place.binding a r) fun act name root => ?_).get
  obtain rfl : a = act := (Root.binding.inj root).1
  exact kept

theorem count_same (A : SoloAgreement.Agree gone y u v) (near : ∀ a, Reads g a → ¬ gone a) :
    countIn v.store g = countIn u.store g := by
  funext r
  obtain ⟨a, eq, reads⟩ := binding_reads g r
  have same := held_same A (near a reads) r
  rw [← eq] at same
  unfold countIn
  rw [same]

theorem offset_same (A : SoloAgreement.Agree gone y u v) (near : Spares gone y u) (o : SiteOffset) :
    offsetAt y fn v o = offsetAt y fn u o := by
  cases o with
  | lit => rfl
  | captured => rfl
  | header => rfl
  | value r here =>
    unfold offsetAt
    dsimp only
    rw [A.strand]
    cases look : u.strand? y with
    | none => rfl
    | some x =>
      cases frames : x.frames with
      | nil => simp only [Option.bind_some, frames]
      | cons g fs => simp only [Option.bind_some, frames, count_same A (near x g fs look frames)]

theorem seen_same (A : SoloAgreement.Agree gone y u v) (near : Spares gone y u) (seen : List (Option Nat)) :
    seenAt y fn os v seen = seenAt y fn os u seen := by
  unfold seenAt
  congr 1
  funext ⟨o, i⟩
  show (offsetAt y fn v o).or _ = (offsetAt y fn u o).or _
  rw [offset_same A near]

theorem row_same (A : SoloAgreement.Agree gone y u v) : rowFrame? v (.strand y) = rowFrame? u (.strand y) := by
  unfold rowFrame?
  dsimp only
  rw [A.strand]

theorem stands_same (A : SoloAgreement.Agree gone y u v) (here : SPos) :
    standsAt y fn here v = standsAt y fn here u := by
  unfold standsAt
  rw [row_same A, A.strand]

/-- The frame whose row a strand runs is its first. -/
theorem row_frame (row : rowFrame? u (.strand y) = some g) :
    ∃ x fs, u.strand? y = some x ∧ x.frames = g :: fs := by
  simp only [rowFrame?, Option.bind_eq_some_iff] at row
  obtain ⟨x, look, top⟩ := row
  split at top
  · obtain ⟨fs, frames⟩ := List.head?_eq_some_iff.mp top
    exact ⟨x, fs, look, frames⟩
  · cases top

/-- What a statement's place takes of the run, an offset read or one the ledger
keeps, is the same. -/
theorem member_same {prm : RowParams} {src : Source} (A : SoloAgreement.Agree gone y u v) (near : Spares gone y u)
    (B : Kernel.Ledger.Agree gone L K) (own : ¬ gone (y, 0)) (i : Nat) (o : SiteOffset) :
    memberOffset prm src v K y seen i o = memberOffset prm src u L y seen i o := by
  unfold memberOffset
  by_cases read : o.isRead = true
  · rw [if_pos read, if_pos read]
  rw [if_neg read, if_neg read, row_same A]
  cases row : rowFrame? u (.strand y) with
  | none => rfl
  | some g =>
    obtain ⟨x, fs, look, frames⟩ := row_frame row
    have left : Kernel.Ledger.SameAt (y, 0) (L.atLaunch prm src g) (K.atLaunch prm src g) := by
      unfold Kernel.Ledger.atLaunch
      cases flowOf prm src g.point with
      | none => exact B _ own
      | some w => exact (B.leave (w := w) (near x g fs look frames _ (.inl rfl))) _ own
    show launchOffset (K.atLaunch prm src g) (y, 0) o = launchOffset (L.atLaunch prm src g) (y, 0) o
    cases o with
    | lit => rfl
    | value => rfl
    | captured root formed holder =>
      unfold launchOffset
      dsimp only
      rw [left.refs holder]
    | header loop holder root i =>
      unfold launchOffset
      dsimp only
      rw [left.headers]

/-- A run of one strand from a launch is one from a machine that agrees with it
for the strand: the same offsets are read, and the machines and the ledgers
still agree at the end. -/
theorem path_same (path : OffsetsSeen c env y fn os start initial u seen L)
    (A : SoloAgreement.Agree gone y start start') (B : Kernel.Ledger.Agree gone initial initial')
    (far : ∀ act, gone act → ¬ y <+: act.1) (sound : Sound start) (sound' : Sound start')
    (used : ∀ d ∈ start.members, Lineage.Reserved start d.1)
    (used' : ∀ d ∈ start'.members, Lineage.Reserved start' d.1)
    (along : ∀ b, StepsAlone c env.solo y (fun _ => True) start b →
      Spares gone y b ∧ (∀ x, b.strand? y = some x → x.mode = .run) ∧
      ∀ d, stepBy c env.solo b y = some d → Local gone y b d) :
    ∃ v K, OffsetsSeen c env y fn os start' initial' v seen K ∧ SoloAgreement.Agree gone y u v ∧
      Kernel.Ledger.Agree gone L K ∧ Spares gone y u := by
  suffices all : StepsAlone c env.solo y (fun _ => True) start u ∧ Known u ∧ Sound u ∧
      ∃ v K, OffsetsSeen c env y fn os start' initial' v seen K ∧ SoloAgreement.Agree gone y u v ∧
        Kernel.Ledger.Agree gone L K ∧ Known v ∧ Sound v by
    obtain ⟨run, _, _, v, K, there, A, B, _, _⟩ := all
    exact ⟨v, K, there, A, B, (along u run).1⟩
  induction path with
  | start =>
    have there := OffsetsSeen.start (c := c) (env := env) (y := y) (fn := fn) (os := os) (start := start')
      (initial := initial')
    rw [seen_same A (along start (.refl _)).1] at there
    exact ⟨.refl _, ⟨sound.inv, used⟩, sound, _, _, there, A, B, ⟨sound'.inv, used'⟩, sound'⟩
  | @step u next seen L _ step ih =>
    obtain ⟨run, known, su, v, K, there, A, B, known', sv⟩ := ih
    obtain ⟨near, mode, names⟩ := along u run
    have stepU : stepAt c env.solo u (.strand y) = some next := step
    obtain ⟨v', stepV, _, A'⟩ := A.solo su sv far (names next step) step
    have stepV' : stepAt c env.solo v (.strand y) = some v' := stepV
    obtain ⟨added, eq, eq'⟩ := A.born su sv far (names next step) known.used known'.used step stepV
    have longer : StepsAlone c env.solo y (fun _ => True) start next :=
      run.trans (.step _ _ _ trivial step (.refl _))
    have more := OffsetsSeen.step there stepV
    rw [seen_same A' (along next longer).1] at more
    refine ⟨longer, known.step stepU, su.step stepU, v', _, more, A', ?_, known'.step stepV', sv.step stepV'⟩
    refine B.step A'.ended A.strand mode A.acts (fun f row => ?_) (by rw [eq, eq', List.drop_left, List.drop_left])
    obtain ⟨x, fs, look, frames⟩ := row_frame row
    have close := near x f fs look frames
    exact ⟨close _ (.inl rfl), count_same A close, held_same A (close _ (.inl rfl))⟩

end Kernel.VisitAgreement

namespace Kernel.AccessComparison

open SoloAgreement VisitAgreement CalleeRows

variable {c : Started SiteCode} {env : Env} {ty : SourceTyping} {m n p q u : Machine SourcePt} {a : StepSource}
  {j : Nat} {y : StrandId} {k : MemberKey} {fn : String} {os : List SiteOffset} {seen : List (Option Nat)}
  {initial initial' L : Kernel.Ledger}

/-- What a member's run alone from one launch reads is what its run alone from
any other reads that steps recording no events bring together with it, where
the two ledgers the launches leave agree for the member: the same value of each
offset, at the same statement. -/
theorem Meet.seen (h : Meet c env m n) (I : Inputs c env) (rowsOf : CalleeRows.Inputs c ty)
    (left : Reached c env m) (right : Reached c env n)
    (free : ¬ Race m.trace) (free' : ¬ Race n.trace) (first : stepAt c env.unordered m a = some p)
    (second : stepAt c env.unordered n a = some q) (live : a ≠ .terminate) (vx : stepEvents m p ≠ [])
    (vy : stepEvents n q ≠ []) (running : p.ended = none) (new : (m.counts (m.originOf a.concerns)).started ≤ j)
    (id : y = m.originOf a.concerns ++ [j]) (there : Lineage.Present p y) (listed : (y, k) ∈ p.members)
    (ledgers : Kernel.Ledger.Agree (fun act => ¬ Same act p q) initial initial')
    (path : OffsetsSeen c env y fn os p initial u seen L)
    (rows : ∀ b, StepsAlone c env.solo y (fun _ => True) p b → SoloRow c env b y) :
    ∃ v K, OffsetsSeen c env y fn os q initial' v seen K ∧
      (∀ here, standsAt y fn here v = standsAt y fn here u) ∧
      ∀ prm src i o, memberOffset prm src v K y seen i o = memberOffset prm src u L y seen i o := by
  obtain ⟨agree, far, along⟩ := h.twins I left right free free' first second live vx vy running new id there
    listed rows
  have reachP : Reached c env p := left.tail first
  have reachQ : Reached c env q := right.tail second
  have used : ∀ {b : Machine SourcePt}, Reached c env b → Known b := fun reach =>
    reaches_invariant (c := c) (env := env.unordered) (m₀ := Machine.start c) Known (Known.initial c)
      (fun _ _ _ _ h step => h.step step) reach
  have all : ∀ b, StepsAlone c env.solo y (fun _ => True) p b →
      Spares (fun act => ¬ Same act p q) y b ∧ (∀ x, b.strand? y = some x → x.mode = .run) ∧
      ∀ d, stepBy c env.solo b y = some d → Local (fun act => ¬ Same act p q) y b d := by
    intro b run
    obtain ⟨at_, reached, names⟩ := along b run
    refine ⟨fun x g fs look frames act reads differ => differ (reached act (.inr ?_)),
      fun x look => at_.mode x (List.mem_of_find?_eq_some look) (Lineage.foundId look), names⟩
    exact MemberHomes.homesAbove at_.state at_.sound.everyone at_.sound.inv
      (MemberHomes.alignedAlone rowsOf reachP run).2 look frames reads
  obtain ⟨v, K, there', A, B, near⟩ := path_same path agree ledgers far (.reached reachP) (.reached reachQ)
    (used reachP).used (used reachQ).used all
  exact ⟨v, K, there', stands_same A, fun _ _ i o =>
    member_same A near B (fun differ => far _ differ (List.prefix_refl _)) i o⟩

#print axioms Meet.seen

end Kernel.AccessComparison
