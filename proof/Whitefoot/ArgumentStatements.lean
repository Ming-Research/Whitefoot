import Whitefoot.ArgumentPaths
import Whitefoot.Concurrency
import Whitefoot.ViewsAgree

/-!
# Argument paths still select what was passed [EFF-5, REF-1]

`ArgumentsStillSelect` states what `RowApartSound` takes of the paths a call
passed (`ArgumentsStillSelectAt`): while the activation is in use, they select
in the present store what they selected at the call. The caller judged them
against what the callee may write [EFF-5], and a started activation's
arguments stay lent until its join [WAIT-3].

A step's selection also reads the words of a window. `WritesNameOnlyLengths`
and `LengthFallsWithElements` say what a write to them comes with: a row that
only writes a window's `len` is judged beside `a[3]` as one that keeps the
elements [WIN-2], so an operation that takes elements away has to name them.
`SuppliedWritesWithinCallAt` says the same of a definition the build supplies,
which has no body the program shows, and `SiblingsKeepArguments` takes from
part L12 what no row says: that the members of an overlapped run leave each
other's arguments alone.
-/

namespace Kernel

variable {T K C P : Type}

/-- Path `a` is a write shown at point `pt`, read at node `i` of function
`fn`: one its node contributes, the call it makes included
(`nodeContributes`), or, in the code of a definition the build supplies, which
has no node, one of the function's row, read at its first state. -/
def Realization.WriteShown (r : Realization T P) (prog : Prog T K) (pt : P) (fn : String) (i : Nat) (a : CodePath) :
    Prop :=
  (∃ f b, AtNode prog r pt fn i f b ∧ ∃ x ∈ nodeContributes prog b i, x.write = true ∧ a = x.path) ∨
  (r.supplied pt = some fn ∧ i = 0 ∧ ∃ f, prog.fn? fn = some f ∧ ∃ e ∈ f.boundary.row, e.cat = .writes ∧
    a = { root := .refParam e.root, steps := e.steps })

/-- Owed by the reading of a program (#762): a write that a node contributes,
that of a window operation or a host function it calls included, or that a
function's row states, names no word of a window's descriptor but its `len`.
No assignment target is a measure [TYPE-2], and of the measures an operation's
row names only `len` among its writes [OP-10, PRE-1]. -/
def WritesNameOnlyLengths [TypeSys T] [ContractReads K] (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ (fn : String) (f : Fn T K) (b : BodyView T) (i : Nat) (a : CodePath) (l : Loc T) (q : Nat),
    prog.fn? fn = some f → f.body = some b →
    ((∃ x ∈ nodeContributes prog b i, x.write = true ∧ a = x.path) ∨ (true, a) ∈ comparedCovers f.boundary) →
    (r.states fn i).resolve a = some l → l.last? = some (.measure q) → q = Layout.len

/-- The type of the storage a step selects an element, elements or a named part
of. -/
def StepR.windowBase : StepR T → Option T
  | .index t _ | .segment t _ | .range t _ _ | .segAll t | .page t _ | .part t _ => some t
  | _ => none

/-- A path of a frame reads the storage at `w` as a window in the store of
machine `m`: at machine `m` or one before it a frame runs at a node, and some
path there, or its known prefix, has a step below a window that the steps
before it select `w` as, under the frame's values then and with its references
as they were (`Store.recall`). -/
def Realization.WindowAt [DecidableEq T] [Code C P] (r : Realization T P) (c : C) (env : Env) (m : Machine P)
    (w : Place) : Prop :=
  ∃ (n : Machine P) (s : StrandId) (st : Strand P) (g : Frame P) (fn : String) (i : Nat) (a : CodePath)
    (l l' : Loc T) (step : StepR T) (ts : List (StepR T)) (t : T),
    Reaches c env n m ∧ RunningFrame c env n s st g ∧ r.site g.point = some (fn, i) ∧
    (r.states fn i).resolve a = some l ∧
    ((l'.extend [step]).extend ts = l ∨ (l'.extend [step]).extend ts = .path l.known) ∧
    step.windowBase = some t ∧ (r.states fn i).tc.window t = true ∧
    l'.select (r.states fn i).tc (r.val n g) (n.store.recall m.store g.act) g.act (r.targets n g) = some (.one w)

/-- Frame `g` of machine `m₀` made the host call whose outcome strand `s` waits
for at machine `m`: it ran in `s`, whose step from `m₀` left it at that call.
The frame has since stood at the point the call goes on at, so only `g` tells
which node called. -/
def HostCallMadeAt [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) (m₀ : Machine P) (g : Frame P) :
    Prop :=
  ∃ (st₀ x st : Strand P) (m₁ : Machine P) (k : Nat) (dest : Place) (writes : List Place) (next : P),
    RunningFrame c env m₀ s st₀ g ∧ stepBy c env m₀ s = some m₁ ∧ Reaches c env m₁ m ∧
    m₁.strand? s = some x ∧ x.mode = .host k dest writes next none ∧
    m.strand? s = some st ∧ st.mode = .host k dest writes next none ∧ st.origin = x.origin

/-- Owed by the reading of a program (#762) and the operations' rows (#1225):
where a step leaves the window at `w` (`Realization.WindowAt`) a smaller `len` or another `head`, some
write shown at the step's point (`Realization.WriteShown`) selects `w` or a
place above it, or is the last or the filled part of the window at `w`
[WIN-2, OP-10]; or the step returns a result to a place at or above `w`
[OP-12]. A step is one of a running frame, or the host's production of the
outcome a strand waits for [HOST-2], whose writes are those of the call: they
are read at the frame that made it, in its machine (`HostCallMadeAt`), where
the row named the places. -/
def LengthFallsWithElements [DecidableEq T] [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) :
    Prop :=
  ∀ (m m' : Machine P) (src : StepSource) (s : StrandId) (st : Strand P) (fr : Frame P) (rest : List (Frame P))
    (m₀ : Machine P) (g : Frame P) (w : Place),
    Reaches c env (Machine.start c) m → stepAt c env m src = some m' → m.strand? s = some st →
    st.frames = fr :: rest →
    (src = .strand s ∧ st.pending = [] ∧ st.mode = .run ∧ m₀ = m ∧ g = fr ∨
      src = .host s ∧ HostCallMadeAt c env m s m₀ g) →
    ((∃ k k', wordAt m.store w Layout.len = some k ∧ wordAt m'.store w Layout.len = some k' ∧ k' < k) ∨
      ∃ k k', wordAt m.store w Layout.head = some k ∧ wordAt m'.store w Layout.head = some k' ∧ k' ≠ k) →
    r.WindowAt c env m w → (∃ d ∈ fr.dests, d.covers w = true) ∨
    ∃ fn i a, r.WriteShown prog g.point fn i a ∧
      ((∃ q ∈ r.placesAt m₀ g fn i a, q.covers w = true) ∨
        ∃ (a₀ : CodePath) (p : WinPart), (p = .last ∨ p = .filled) ∧
          a = { a₀ with steps := a₀.steps ++ [.part p] } ∧ w ∈ r.placesAt m₀ g fn i a₀)

/-- A condition on the build's implementations of appendix A's definitions
[PRE-1, FN-1], read in the paths of the caller: `SuppliedMeets` (`Safety.lean`)
is that condition on the trusted base, and the reading of a program (#762)
carries it to the substituted row. At a running frame at a point of a supplied
definition, in an activation a call began, a write of its row is of a binding of
the activation, claims a one-word cell's word, which no row names [SHARE-3], or
lies under a place that a write of the row the call substituted named where the
activation began. Where the row's accesses leave a window outside the
activation a smaller `len` or another `head`, a write of the substituted row
selected the window or a place above it, or the last or the filled part of the
window [OP-10]. -/
def SuppliedWritesWithinCallAt [DecidableEq T] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (n : Machine P) : Prop :=
  ∀ (m₀ m₁ : Machine P) (s₀ s : StrandId) (st₀ st : Strand P) (g fr : Frame P) (gn : String) (k : Nat) (gf f : Fn T K)
    (gb : BodyView T) (site : CallSite) (store : Store) (evs : List RowEvent) (ctl : Control P),
    BeginsAt c env m₀ s₀ st₀ g m₁ fr.act → Reaches c env m₁ n → AtNode prog r g.point gn k gf gb →
    (gb.node k).callSite? = some site → prog.fn? site.callee = some f → RunningFrame c env n s st fr →
    r.supplied fr.point = some site.callee →
    execRow st.reach (Code.rowAt c fr.point fr.act) n.store [] = .ok store evs ctl →
    let written := (f.boundary.substRow site.args).filter (·.access.write)
    (∀ a ∈ RowEvent.accesses evs, a.writes = true → a.claim = false → (∀ x, a.place.root ≠ .binding fr.act x) →
      ∃ e ∈ written, ∃ q ∈ r.placesAt m₀ g gn k e.access.path, q.covers a.place = true) ∧
    ∀ w : Place, (∀ x, w.root ≠ .binding fr.act x) →
      ((∃ j j', wordAt n.store w Layout.len = some j ∧ wordAt store w Layout.len = some j' ∧ j' < j) ∨
        ∃ j j', wordAt n.store w Layout.head = some j ∧ wordAt store w Layout.head = some j' ∧ j' ≠ j) →
      r.WindowAt c env n w →
      ∃ e ∈ written, (∃ q ∈ r.placesAt m₀ g gn k e.access.path, q.covers w = true) ∨
        ∃ (a₀ : CodePath) (p : WinPart), (p = .last ∨ p = .filled) ∧
          e.access.path = { a₀ with steps := a₀.steps ++ [.part p] } ∧ w ∈ r.placesAt m₀ g gn k a₀

/-- Owed by part L12's judgment of an overlapped run [PAR-1, PAR-2], which
#2067 proves: a step under one taken member of a run, however deep, keeps the
arguments of each activation in use under another member of it
(`ActivationKeepsArguments`), in every step passed before machine `m`. The
members' accesses are disjoint where they may overlap, and no row of either
says so. -/
def SiblingsKeepArguments [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (n n' : Machine P) (src : StepSource) (y z : StrandId) (key key' : MemberKey) (act : ActId),
    Reaches c env (Machine.start c) n → stepAt c env n src = some n' → Reaches c env n' m →
    (y, key) ∈ n'.members → (z, key') ∈ n'.members → key.taken = true → key'.taken = true →
    key.origin = key'.origin → key.site = key'.site → y ≠ z → y <+: src.concerns → z <+: act.1 →
    InUse c env n' act → ActivationKeepsArguments c env prog r n act → ActivationKeepsArguments c env prog r n' act

/-- In an execution of code that realizes an accepted program, the paths passed
for an activation's reference arguments select, while the activation is in use
at machine `m`, what they selected when it began (`ArgumentsStillSelectAt`):
nothing the activation or one beside it writes takes the storage they name away
or moves it. A callee writes only under the paths its row substitutes, which
the call proved apart from the other arguments; a started activation was passed
values alone [WAIT-3], so its starter may write what it goes on with; the
members of an overlapped run keep to themselves; a row names only places its
frame may name; and a window whose elements move or leave has a write that
names them. #2064 proves it.

The premises are chapter 9's, those of `RowApartSound` among them, and speak of
the machines up to `m`. Of chapter 7's judgments it takes two facts, that the
paths stand at the call (`PassedPathsStandAt`) and that the references each
frame holds are well formed (`FramesHoldReferencesAt`), and not that chapter 7
accepts the calls: its rows end before a window part, so it holds `a[3]` and
the append slot of `a` to overlap, and a call that passes `&a[3]` and `&a` to a
callee that appends to the second is one this statement speaks of. -/
def ArgumentsStillSelect : Prop :=
  ∀ (T K C P : Type) [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
    (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (m : Machine P),
    Accepted prog r.states → RealizesCalls c env prog r → ControlCellsStructural c prog r →
    MembersRealized c prog r → SuppliedCodeConfined c prog r → ConstArgsUnwritten prog →
    PathsResolveByStep prog r → (∀ fn i, LawfulCells (r.states fn i).tc) →
    (∀ f ∈ prog, f.boundary.NamesNoSummary) → WritesNameOnlyLengths prog r →
    LengthFallsWithElements c env prog r → RowWritesCovered c env prog r → StartArgsAreValues (P := P) c →
    Reaches c env (Machine.start c) m → m.ended = none → RowsStayLocalIn c env m →
    SiblingsKeepArguments c env prog r m → PassedPathsStandAt c env prog r m →
    (∀ n, Reaches c env n m →
      CoverPositionsKeptAt c env prog r n ∧ ParametersMissOpenedStatesAt c env prog r n ∧
        FramesHoldReferencesAt n ∧ CoverTargetsHeldAt c env prog r n ∧ EntryReferentsApartAt c prog r n ∧
        SuppliedWritesWithinCallAt c env prog r n) →
    (∀ n src n', stepAt c env n src = some n' → Reaches c env n' m → AnswersHoldAt c env r n) →
    ArgumentsStillSelectAt c env prog r m

end Kernel
