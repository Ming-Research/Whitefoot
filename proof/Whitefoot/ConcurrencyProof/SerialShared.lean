module

public import Whitefoot.ConcurrencyProof.SerialLevels

/-!
# What the seven parts between two adjacent levels share

`SerialLevels.lean` relates a machine `m` of a serial execution at one level to
one `n` at the level above. The seven parts all ask what a step of `n` does to
the sites put back on their starters' stacks. This file states it once.

Each site has a region (`LevelSite.region`, `LevelSite.actRegion`): the
activations of its members and those its cells are in. Putting the site back
changes `n` in its region and at its starter alone (`LowerLocal`), and the
regions of two sites are apart (`SitesApart`), so `m` is read off site by site
(`Machine.LevelAt`, `RelatedByRegion`). A step above is of a source outside a
site, which leaves the site as it is (`OutsideKeepsOpen`, `OutsideKeepsBelow`)
and is the same step below (`OutsideRow`, `OutsideStepLowers`), or of the
member that runs, which below is its starter (`MemberStands`). That member's
step below is the one it takes in the run `LevelSite.varied`
(`MemberRowLowers`, `MemberPendingLowers`), but for the cleanup of an object,
which the runs need not owe (`MemberCleanupLowers`). The two runs then go on
(`MemberRunsExtend`), and the site put back after the step is what the
starter's step left (`MemberLevelRebuilt`).

A row is compared between `execRow` and `applyControl`, so that a call, a
launch or a return goes on from its control. In between, a row may have written
a value it read from a copy where the same step's control overwrites it, so the
stores are not yet those of a site put back: `MemberSite.Beside` relates them,
and holds from the start of a step to its end. Machines are compared at a root,
an activation, a strand or a count, never by the order of a list.
-/

@[expose] public section


namespace Kernel

variable {C P Q : Type}

/-! ## The region of a site -/

/-- Whether a part the site is compared at is in root `r`, as the starter
reaches it. -/
def LevelSite.targets (o : LevelSite P) (r : Root) : Prop :=
  ∃ x ∈ o.parts, (o.site.starter.reached x.cell).root = r

/-- The activations of the site's members, those they called included, and
those with a binding that holds a cell. -/
def LevelSite.actRegion (o : LevelSite P) (a : ActId) : Prop :=
  (∃ z ∈ o.ids, z <+: a.1) ∨ ∃ name, o.targets (.binding a name)

/-- The roots the site is put back at: the bindings of its activations, and an
object's state where a cell is in it. -/
def LevelSite.region (o : LevelSite P) : Root → Prop
  | .binding a _ => o.actRegion a
  | r => o.targets r

/-- Two machines hold the same at the site: at its roots and activations, and
in the records of its starter and its members. -/
structure LevelSite.SameAt (o : LevelSite P) (n n' : Machine P) : Prop where
  roots : ∀ r, o.region r → n'.store.root? r = n.store.root? r
  acts : ∀ a, o.actRegion a → (a ∈ n'.store.acts ↔ a ∈ n.store.acts)
  starter : n'.strand? o.site.starter.id = n.strand? o.site.starter.id
  members : ∀ z ∈ o.ids, n'.strand? z = n.strand? z

/-- What putting the site back gives is the same: at its roots and
activations, and in the record of its starter. -/
structure LevelSite.SameLowered (o : LevelSite P) (r r' : Machine P) : Prop where
  roots : ∀ x, o.region x → r'.store.root? x = r.store.root? x
  acts : ∀ a, o.actRegion a → (a ∈ r'.store.acts ↔ a ∈ r.store.acts)
  starter : r'.strand? o.site.starter.id = r.strand? o.site.starter.id

/-- Source `s` is neither the site's starter nor one of its members, nor below
a member. -/
def LevelSite.Outside (o : LevelSite P) (s : StepSource) : Prop :=
  s.concerns ≠ o.site.starter.id ∧ ∀ z ∈ o.ids, ¬ z <+: s.concerns

/-! ## The relation read site by site -/

/-- `m` holds what each site of `os` put back by itself holds in the site's
region and at its starter, and what `n` holds everywhere else. -/
structure Machine.LevelAt (L : Nat) (m n : Machine P) (os : List (LevelSite P)) : Prop where
  sites : ∀ o ∈ os, ∃ r, o.lower n = some r ∧
    (∀ x, o.region x → m.store.root? x = r.store.root? x) ∧
    (∀ a, o.actRegion a → (a ∈ m.store.acts ↔ a ∈ r.store.acts)) ∧
    (m.strand? o.site.starter.id).map Strand.bare = (r.strand? o.site.starter.id).map Strand.bare
  roots : ∀ x, (∀ o ∈ os, ¬ o.region x) → m.store.root? x = n.store.root? x
  acts : ∀ a, (∀ o ∈ os, ¬ o.actRegion a) → (a ∈ m.store.acts ↔ a ∈ n.store.acts)
  gone : ∀ s, n.levelMember L s = true → m.strand? s = none
  strands : ∀ s, n.levelMember L s = false → (∀ o ∈ os, o.site.starter.id ≠ s) →
    (m.strand? s).map Strand.bare = (n.strand? s).map Strand.bare
  members : ∀ x, x ∈ m.members ↔
    x ∈ n.members.map fun (y, k) => (y, { k with taken := k.taken && k.origin.length != L })

section
variable [Code C P]

/-- `n` is a machine of a serial execution at the level `L + 1`, of a choice
whose premises hold. -/
structure LevelAbove (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (n : Machine P) : Prop where
  faithful : ChoiceFaithful (P := P) c env J T
  outside : SerialReaches c (env.below (L + 1)) (Machine.start c) n

/-- `o` is an open site of `n` that an origin of length `L` reached. -/
structure LevelSite.OpenAt (c : C) (env : Env) (T : CellDomain) (L : Nat) (o : LevelSite P)
    (n : Machine P) : Prop where
  level : o.site.frame.origin.length = L
  isOpen : o.Open c (env.below (L + 1)) T n

/-- The sites `os` of `n` are those `LevelRelated` asks for: each open, one for
each starter, and one for every starter that waits for a member of a site an
origin of length `L` reached. -/
structure Machine.LevelSites (c : C) (env : Env) (T : CellDomain) (L : Nat) (n : Machine P)
    (os : List (LevelSite P)) : Prop where
  distinct : (os.map (·.site.starter.id)).Nodup
  sites : ∀ o ∈ os, o.OpenAt c env T L n
  covers : ∀ st ∈ n.strands, ∀ z, n.levelMember L z = true → st.mode.joins z = true →
    ∃ o ∈ os, o.site.starter.id = st.id

/-! ## Sites of one machine -/

/-- Putting an open site back changes `n` in the site's region and at its
starter alone, and in no other part but the trace and the ends of bindings.
What it gives there depends on what `n` holds there alone. -/
def LowerLocal : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (n : Machine P) (o : LevelSite P),
    LevelAbove c env J T L n → o.OpenAt c env T L n →
    ∀ r, o.lower n = some r →
      (∀ x, ¬ o.region x → r.store.root? x = n.store.root? x) ∧
      (∀ a, ¬ o.actRegion a → (a ∈ r.store.acts ↔ a ∈ n.store.acts)) ∧
      (∀ s, s ≠ o.site.starter.id → r.strand? s = n.strand? s) ∧
      (r.objects = n.objects ∧ r.origins = n.origins ∧ r.members = n.members ∧ r.ended = n.ended) ∧
      ∀ n' : Machine P, o.SameAt n n' → ∃ r', o.lower n' = some r' ∧ o.SameLowered r r'

/-- Two sites of one level open at once are of different contexts, so no root
and no activation is in the regions of both. -/
def SitesApart : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (n : Machine P) (o p : LevelSite P),
    LevelAbove c env J T L n → o.OpenAt c env T L n → p.OpenAt c env T L n →
    o.site.starter.id ≠ p.site.starter.id →
      (∃ x, x ≠ [] ∧ IsContext n x ∧ ¬ (x <+: o.site.starter.id ↔ x <+: p.site.starter.id)) ∧
      (∀ x, o.region x → ¬ p.region x) ∧ ∀ a, o.actRegion a → ¬ p.actRegion a

/-- The relation of `LevelRelated` may be read, and shown, site by site. The
machines and the sites are any that meet the premises, so a step of both, a
step of `n` alone, a site fewer and a site more are all shown by it. -/
def RelatedByRegion : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n : Machine P) (os : List (LevelSite P)),
    LevelAbove c env J T L n → n.LevelSites c env T L os →
      (((∀ o ∈ os, (o.lower n).isSome = true) ∧ Machine.LevelHolds L m n (n.lowered os)) ↔
        m.LevelAt L n os)

/-! ## A source outside a site -/

/-- A serial step of a source outside an open site, the host's termination
aside, leaves the site open with the same records, changes nothing `n` holds
at the site, and leaves what putting it back gives. The step is of `n` alone
and may be any: a launch the two levels treat differently, or a join that the
level below does not take. -/
def OutsideKeepsOpen : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (n n' : Machine P) (o : LevelSite P) (s : StepSource),
    LevelAbove c env J T L n → o.OpenAt c env T L n → s ≠ .terminate → o.Outside s →
    ¬ AfterIncomplete n (n.originOf s.concerns) → stepAt c (env.below (L + 1)) n s = some n' →
      o.OpenAt c env T L n' ∧ o.SameAt n n' ∧
      ∀ r, o.lower n = some r → ∃ r', o.lower n' = some r' ∧ o.SameLowered r r'

/-- A serial step of the level below of such a source changes nothing `m` holds
at the site, whatever launch it is. -/
def OutsideKeepsBelow : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n m' : Machine P) (os : List (LevelSite P)) (s : StepSource),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n → n.LevelSites c env T L os →
    m.LevelAt L n os → s ≠ .terminate → (∀ o ∈ os, o.Outside s) →
    ¬ AfterIncomplete m (m.originOf s.concerns) → stepAt c (env.below L) m s = some m' →
      ∀ o ∈ os, o.SameLowered m m'

/-- The row of a strand outside every open site runs below with the same
events and the same control. The stores after it hold the same outside the
sites, and each site is as it was in either. The strand takes the row's step
above: what a row's places are is known of the steps an execution takes. -/
def OutsideRow : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n n' : Machine P) (os : List (LevelSite P)) (s : StrandId) (st : Strand P) (f : Frame P)
    (fs : List (Frame P)) (above : Store) (evs : List RowEvent) (ctl : Control P),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n → n.LevelSites c env T L os →
    m.LevelAt L n os → (∀ o ∈ os, o.Outside (.strand s)) → n.ended = none →
    ¬ AfterIncomplete n (n.originOf s) → n.strand? s = some st → st.completed = false → st.pending = [] →
    st.mode = .run → st.frames = f :: fs →
    execRow st.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl →
    stepBy c (env.below (L + 1)) n s = some n' →
      ∃ (st' : Strand P) (below : Store), m.strand? s = some st' ∧ st'.bare = st.bare ∧
        execRow st'.reach (Code.rowAt c f.point f.act) m.store [] = .ok below evs ctl ∧
        (∀ x, (∀ o ∈ os, ¬ o.region x) → below.root? x = above.root? x) ∧
        (∀ o ∈ os, ∀ x, o.region x →
          above.root? x = n.store.root? x ∧ below.root? x = m.store.root? x) ∧
        (above.acts = n.store.acts ∧ below.acts = m.store.acts)

/-- A serial step of a source outside every open site is a step of the level
below, and the same sites relate the machines after it. A launch counts where
the two levels treat its site alike: its origin is not of length `L`, or `env`
does not take the site. The host's termination does not count. -/
def OutsideStepLowers : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n n' : Machine P) (os : List (LevelSite P)) (s : StepSource),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n → n.LevelSites c env T L os →
    m.LevelAt L n os → s ≠ .terminate → (∀ o ∈ os, o.Outside s) →
    ¬ AfterIncomplete n (n.originOf s.concerns) →
    (serialKind c n s = .launch → (n.originOf s.concerns).length ≠ L ∨
      env.overlap (n.originOf s.concerns) (n.counts (n.originOf s.concerns)).sites = false) →
    stepAt c (env.below (L + 1)) n s = some n' →
      ∃ m', stepAt c (env.below L) m s = some m' ∧ m'.LevelShared n' ∧ n'.LevelSites c env T L os ∧
        m'.LevelAt L n' os

/-- Strand `s` can step as far as strands decide: it has not completed, and it
waits at no join of a strand that has not. -/
def Machine.Moves (n : Machine P) (s : StrandId) : Prop :=
  ∃ st, n.strand? s = some st ∧ st.completed = false ∧
    ∀ ids cells next, st.mode = .joining ids cells next → st.pending = [] → waitingAtJoin n ids = none

/-- A source of `n` that is not late has its turn below exactly where it has it
above, and is not late there: the source below runs the same origin, and the
two machines have taken the same ordered effects. Neither is exhausted. A
source that is the host's production is of a context, never of a member of a
site put back, which has no strand below. -/
def SerialTurnKept : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n : Machine P) (s : StepSource),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n →
    (∀ z, s = .host z → n.levelMember L z = false) → n.Moves s.concerns →
    ¬ AfterIncomplete n (n.originOf s.concerns) →
      m.originOf (s.under L n).concerns = n.originOf s.concerns ∧
      ¬ AfterIncomplete m (m.originOf (s.under L n).concerns) ∧
      (n.exhausted (env.below (L + 1)) = false ∧ m.exhausted (env.below L) = false) ∧
      ∀ e, stepInTurn (env.below L) m (s.under L n).concerns e =
        stepInTurn (env.below (L + 1)) n s.concerns e

/-! ## The member that runs -/

/-- The event a row of member `z` makes, as its starter makes it on its own
stack (`MemberSite.onStack`). -/
def RowEvent.onStack (b : MemberSite P) (z : StrandId) : RowEvent → RowEvent
  | .access a v => .access { a with place := b.onStack z a.place } v
  | .refBind r ts support => .refBind (b.onStack z ⟨r, []⟩).root ts support

/-- Where the comparison of a running member stands: the strand with record `x`
in `n` is the first member of the open site `o` that has not completed, and
`y` is its starter's record in `m`. -/
structure Machine.Running (c : C) (env : Env) (T : CellDomain) (L : Nat) (m n : Machine P)
    (os : List (LevelSite P)) (o : LevelSite P) (x : Strand P) (later : List (Strand P))
    (y : Strand P) : Prop where
  pair : LevelPair c env T L m n
  sites : n.LevelSites c env T L os
  holds : m.LevelAt L n os
  listed : o ∈ os
  unended : n.ended = none
  first : (o.split n).2 = x :: later
  starter : m.strand? o.site.starter.id = some y

/-- Whether `r` is the binding of a copy of member `z`. -/
def Root.copyOf (z : StrandId) : Root → Prop
  | .binding a name => a = (z, 0) ∧ name.startsWith copyPrefix = true
  | _ => False

/-- What the starter's store `below` and the store `alone` of the run
`LevelSite.varied` have in common at a point of a step of member `z`. `base` is
the starter's store before the step, `acts` the member's activations before the
step and those it has begun, one it has ended included, `log` the program
accesses the run has made in the step, and `freed` the root the step has emptied
to clean up an object, which the run need not do.

Each part of a cell in `parts` holds what the copy holds, the member's bindings are the same, its
copies have no binding below, and a place accessed holds the same in both. A
place that no write covers, a record around a written part included, shows what
it showed before the step. Nothing is said of the places of `alone` that the
step has not touched. -/
structure MemberSite.Beside (b : MemberSite P) (parts : List CellPart) (z : StrandId) (base : Store) (acts : ActId → Prop)
    (log : List Access) (freed : Root → Prop) (below alone : Store) : Prop where
  cells : ∀ x ∈ parts, PlaceProjects below (b.starter.reached x.cell) alone (x.copy (z, 0))
  own : ∀ a, acts a → (a ∈ below.acts ↔ a ∈ alone.acts) ∧
    ∀ name, ¬ (Root.binding a name).copyOf z → below.root? (.binding a name) = alone.root? (.binding a name)
  copies : ∀ r : Root, r.copyOf z → below.root? r = none
  accessed : ∀ x ∈ log, PlaceProjects below (b.onStack z x.place) alone x.place
  kept : ∀ p : Place, (∀ a name, p.root = .binding a name → ¬ acts a) → ¬ freed p.root →
    (∀ x ∈ log, x.writes = true → (b.onStack z x.place).covers p = false) →
    below.observe p = base.observe p
  others : ∀ a, ¬ acts a → (a ∈ below.acts ↔ a ∈ base.acts)

/-- The root a strand with record `x` empties next to clean up an object. -/
def Machine.Frees (n : Machine P) (x : Strand P) (r : Root) : Prop :=
  ∃ p walk rest d, x.pending = .release p walk :: rest ∧ n.cleanupObject? p = some d ∧ r = p.root

/-- How the two runs of site `o` go on beside a step of its running member `z`
from `n`. Beside a step of an object's cleanup they stay where they are, and
beside any other each takes one step, to `actual₁` and `varied₁`. Then each
does the cleanup of objects it owes, to `actual` and `varied`, where it owes no
more. -/
structure LevelSite.GoesOn (c : C) (env : Env) (o : LevelSite P) (z : StrandId) (n : Machine P)
    (actual₁ varied₁ actual varied : Machine P) : Prop where
  matched : (n.OwesCleanup z ∧ actual₁ = o.actual ∧ varied₁ = o.varied) ∨
    (¬ n.OwesCleanup z ∧ stepBy c env.solo o.actual z = some actual₁ ∧
      stepBy c env.solo o.varied z = some varied₁)
  beside : varied₁.strand? z = actual₁.strand? z ∧ varied₁.trace = actual₁.trace
  cleaned : StepsAlone c env.solo z (·.OwesCleanup z) actual₁ actual ∧
    StepsAlone c env.solo z (·.OwesCleanup z) varied₁ varied
  after : varied.strand? z = actual.strand? z ∧ varied.trace = actual.trace
  rested : ¬ actual.OwesCleanup z

/-- The starter below stands where the running member does: it runs the
member's frames over those of the members after it and its own, in the
member's mode, owes what the member owes, and reaches what it reaches but for
the copies. The run `varied` has the member's frames and mode, and owes the
same program releases and drops; no cleanup of an object heads what it
owes. -/
def MemberStands : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x : Strand P) (later : List (Strand P))
    (y : Strand P),
    ChoiceFaithful (P := P) c env J T → m.Running c env T L n os o x later y →
      (n.levelMember L x.id = true ∧ x.starter = o.site.starter.id ∧ x.completed = false ∧
        x.id ∈ o.ids ∧ x.redirect = (((List.range o.site.cells.length).zip o.site.cells).map fun (i, cl) =>
          (cl.places, copyPlace (x.id, 0) i)) ++ o.site.starter.reach.redirect) ∧
      y.frames = x.frames ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames ∧
      (y.mode = x.mode ∧ y.pending = x.pending.map (Pending.onStack o.site x.id) ∧ y.completed = false) ∧
      (y.reach.holding = x.reach.holding ∧ y.reach.readOnly = x.reach.readOnly ∧
        y.reach.redirect = o.site.starter.reach.redirect) ∧
      ∃ v, o.varied.strand? x.id = some v ∧ MemberControl n o.varied x v

/-- Where the running member's next step is a row, the run `varied` executes
the same row and so does the starter below. The starter's row ends in the
control of `varied`'s, makes its events with each copy read as the cell it
stands for, and leaves a store beside the run's (`MemberSite.Beside`). The
member's own row in `n` may carry other values, since it read its copy: it is a
step of the same kind.

The stores are not those of the site put back until the control is applied. A
row may write a value it read from a copy outside the member's own bindings and
its control overwrite it, and `MemberSite.Contributions` compares the two runs
only after a whole step (`carriedOver`, `Fixtures/SerialShared.lean`). The site
is compared at what the row accesses. -/
def MemberRowLowers : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n n' : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x : Strand P) (later : List (Strand P))
    (y : Strand P) (f : Frame P) (fs : List (Frame P)) (above : Store) (evs : List RowEvent)
    (ctl : Control P) (e : List Effect),
    ChoiceFaithful (P := P) c env J T → m.Running c env T L n os o x later y →
    x.pending = [] → x.mode = .run → x.frames = f :: fs →
    execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl →
    stepStrand c (env.below (L + 1)) n x.id = .next n' e → o.Holds c env n'.touches →
      ∃ (v : Strand P) (alone below : Store) (evs' : List RowEvent) (ctl' : Control P),
        o.varied.strand? x.id = some v ∧ v.pending = [] ∧ v.frames = x.frames ∧ v.reach = x.reach ∧
        execRow v.reach (Code.rowAt c f.point f.act) o.varied.store [] = .ok alone evs' ctl' ∧
        execRow y.reach (Code.rowAt c f.point f.act) m.store [] =
          .ok below (evs'.map (RowEvent.onStack o.site x.id)) ctl' ∧
        ctl'.serialKind = ctl.serialKind ∧
        o.site.Beside o.parts x.id m.store (· ∈ x.activations) (RowEvent.accesses evs') (fun _ => False) below alone

/-- Where the running member owes a program release or a drop next, the run
`varied` owes it next too. For a release the place the starter releases holds
what the run's holds, and emptying both leaves the starter's store beside
the run's. For a drop the starter's activation has the run's bindings, the
copies aside. -/
def MemberPendingLowers : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n n' : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x : Strand P) (later : List (Strand P))
    (y : Strand P) (owed : Pending) (rest : List Pending) (e : List Effect),
    ChoiceFaithful (P := P) c env J T → m.Running c env T L n os o x later y →
    x.pending = owed :: rest → owed.programPlace n = true →
    stepStrand c (env.below (L + 1)) n x.id = .next n' e → o.Holds c env n'.touches →
      (∃ v tail, o.varied.strand? x.id = some v ∧ v.pending = owed :: tail) ∧
      (∀ p walk, owed = .release p walk →
        m.cleanupObject? (o.site.onStack x.id p) = none ∧
        m.store.get? (o.site.onStack x.id p) = o.varied.store.get? p ∧
        ∃ alone below, o.varied.store.put p none = some alone ∧
          m.store.put (o.site.onStack x.id p) none = some below ∧
          o.site.Beside o.parts x.id m.store (· ∈ x.activations) [{ kind := .consume, place := p }]
            (fun _ => False) below alone) ∧
      ∀ a, owed = .drop a →
        (a ∈ m.store.acts ↔ a ∈ o.varied.store.acts) ∧
        ∀ name, name.startsWith copyPrefix = false →
          m.store.root? (.binding a name) = o.varied.store.root? (.binding a name)

/-- Where the running member owes the cleanup of an object next, the end of its
life or the release of what it held, the starter owes the same step, and the
object's record, walk and root are the same in both machines. The run `varied`
may owe none: there another handle may be the last. -/
def MemberCleanupLowers : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x : Strand P) (later : List (Strand P))
    (y : Strand P) (owed : Pending) (rest : List Pending) (d : ObjId),
    ChoiceFaithful (P := P) c env J T → m.Running c env T L n os o x later y →
    x.pending = owed :: rest →
    ((∃ receiver, owed = .endOfLife d receiver) ∨
      ∃ p walk, owed = .release p walk ∧ n.cleanupObject? p = some d) →
      owed.onStack o.site x.id = owed ∧
      m.obj? d = n.obj? d ∧ m.walk? d = n.walk? d ∧
      ∀ r, r = .state d ∨ r = .frozen d ∨ r = .word d →
        (∀ q ∈ os, ¬ q.region r) ∧ m.store.root? r = n.store.root? r

/-- After a step of the running member the two runs alone go on beside it
(`LevelSite.GoesOn`), to where they compare with it again. While the member has
not completed, the site with the runs' new machines is open, where what the
copies hold in the run `varied` can be put into the cells of the reduced
machine. The runs alone do not give that, since a cell may be a part of a value,
which holds no reference: the starter's step below does, which
`MemberLevelRebuilt` uses. -/
def MemberRunsExtend : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n n' : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x : Strand P)
    (later : List (Strand P)) (y : Strand P),
    ChoiceFaithful (P := P) c env J T → m.Running c env T L n os o x later y →
    stepBy c (env.below (L + 1)) n x.id = some n' →
      ∃ (x' : Strand P) (actual₁ varied₁ actual varied : Machine P), n'.strand? x.id = some x' ∧
        o.GoesOn c env x.id n actual₁ varied₁ actual varied ∧
        (∃ k, o.site.Starts x.id k ∧
          MemberPosition c (env.below (L + 1)) n' x.id k x' o.site.start actual) ∧
        (x'.completed = false →
          (∀ r, o.reduced n' = some r → ∀ X ∈ o.parts,
            (r.store.put (o.site.starter.reached X.cell)
              (varied.store.get? (X.copy (x.id, 0)))).isSome = true) →
          ({ o with actual, varied, lowerWindows := none } : LevelSite P).OpenAt c env T L n')

/-- A continuing member leaves the starter with exactly the new stack and
queue. The window list is the lower execution's own list, with the original
entries preserved and the local entries justified by waiting frames. -/
structure MemberAdvance (o : LevelSite P) (later : List (Strand P)) (x x' y y' : Strand P) : Prop where
  shape : y'.bare = ({ y with
    frames := x'.frames ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames
    pending := x'.pending.map (Pending.onStack o.site x.id)
    windows := y'.windows } : Strand P).bare
  carry : ∀ current, ReplayPlaces.WindowStack x.id current y x →
    ReplayPlaces.WindowStack x.id current y' x'

/-- After a whole step of the running member that leaves it not completed, any
row, release, drop or cleanup of an object, the sites with the runs' new
machines relate `n'` and `m'`. It takes of `m'` what the step's control or the
owed step gives: the stores are beside each other at `varied₁`, before the run
does a cleanup that `n'` has still to do; a root emptied to clean up an object
is the same in both machines and in no site's region, which
`MemberCleanupLowers` gives; the starter's record is the member's stacked on the
rest; and no other record changed. A member's last return is not here: the next
member runs after it. It is item 1862's. -/
def MemberLevelRebuilt : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n m' n' : Machine P) (os : List (LevelSite P)) (o : LevelSite P) (x x' : Strand P)
    (later : List (Strand P)) (y y' : Strand P) (actual₁ varied₁ actual varied : Machine P)
    (log : List Access),
    ChoiceFaithful (P := P) c env J T → m.Running c env T L n os o x later y →
    stepBy c (env.below (L + 1)) n x.id = some n' → o.Holds c env n'.touches →
    n'.strand? x.id = some x' → x'.completed = false →
    o.GoesOn c env x.id n actual₁ varied₁ actual varied →
    (∀ a, a ∈ log ↔ ∃ e ∈ stepEvents o.varied varied₁, e.kind = .access a) →
    o.site.Beside o.parts x.id m.store (fun a => a ∈ x.activations ∨ a ∈ x'.activations) log (n.Frees x)
      m'.store varied₁.store →
    (∀ r, n.Frees x r → m'.store.root? r = n'.store.root? r ∧ ∀ q ∈ os, ¬ q.region r) →
    m'.strand? o.site.starter.id = some y' →
    MemberAdvance o later x x' y y' →
    (∀ s, s ≠ o.site.starter.id → m'.strand? s = m.strand? s) →
    (∀ z, z ∈ m'.members ↔
      z ∈ n'.members.map fun (w, k) => (w, { k with taken := k.taken && k.origin.length != L })) →
      let os' := os.map fun q =>
        if q.site.starter.id = o.site.starter.id then { o with actual, varied, lowerWindows := some y'.windows } else q
      n'.LevelSites c env T L os' ∧ m'.LevelAt L n' os'

/-- The second clause of `SerialStepsMatch`, at every kind of step: a member of
a differing site that is not late takes the same ordered effects as its
starter below, whether or not the inputs give it its turn. -/
def MemberEffect : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (T : CellDomain) (L : Nat)
    (m n n' : Machine P) (z : StrandId) (e : List Effect),
    ChoiceFaithful (P := P) c env J T → LevelPair c env T L m n →
    n.levelMember L z = true → ¬ AfterIncomplete n (n.originOf z) →
    stepStrand c (env.below (L + 1)) n z = .next n' e →
      ∃ m', stepStrand c (env.below L) m (StepSource.under L n (.strand z)).concerns = .next m' e

end

end Kernel
