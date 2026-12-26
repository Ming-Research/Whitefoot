import Whitefoot.ArgumentPaths
import Whitefoot.OwnProofs.Interface
import Whitefoot.ViewsStatements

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
def WritesNameOnlyLengths [ContractReads K] (prog : Prog T K) (r : Realization T P) : Prop :=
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

/-- Owed by the reading of a program (#762) and the operations' rows (#1225):
where a step leaves the window at `w` (`Realization.WindowAt`) a smaller `len` or another `head`, some
write shown at the step's point (`Realization.WriteShown`) selects `w` or a
place above it, or is the last or the filled part of the window at `w`
[WIN-2, OP-10]; or the step returns a result to a place at or above `w`
[OP-12]. A step is one of a running frame, or the host's production of the
outcome a strand waits for [HOST-2]. -/
def LengthFallsWithElements [DecidableEq T] [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) :
    Prop :=
  ∀ (m m' : Machine P) (src : StepSource) (s : StrandId) (st : Strand P) (fr : Frame P) (rest : List (Frame P))
    (w : Place),
    Reaches c env (Machine.start c) m → stepAt c env m src = some m' → m.strand? s = some st →
    st.frames = fr :: rest → (src = .strand s ∧ st.pending = [] ∧ st.mode = .run ∨ src = .host s) →
    ((∃ k k', wordAt m.store w Layout.len = some k ∧ wordAt m'.store w Layout.len = some k' ∧ k' < k) ∨
      ∃ k k', wordAt m.store w Layout.head = some k ∧ wordAt m'.store w Layout.head = some k' ∧ k' ≠ k) →
    r.WindowAt c env m w → (∃ d ∈ fr.dests, d.covers w = true) ∨
    ∃ fn i a, r.WriteShown prog fr.point fn i a ∧
      ((∃ q ∈ r.placesAt m fr fn i a, q.covers w = true) ∨
        ∃ (a₀ : CodePath) (p : WinPart), (p = .last ∨ p = .filled) ∧
          a = { a₀ with steps := a₀.steps ++ [.part p] } ∧ w ∈ r.placesAt m fr fn i a₀)

/-- In an execution of code that realizes an accepted program, whose two views
agree, the paths passed for an activation's reference arguments select, while
the activation is in use at machine `m`, what they selected when it began
(`ArgumentsStillSelectAt`): nothing the activation or one beside it writes
takes the storage they name away or moves it. A callee writes only under the
paths its row substitutes, which the call proved apart from the other
arguments; the caller writes nothing it lent before the call returns or the
join; and a window whose elements move or leave has a write that names them.
The premises on answers speak of the machines before `m`. #2064 proves it. -/
def ArgumentsStillSelect : Prop :=
  ∀ (C P T K : Type) [Code C P] [DecidableEq T] [TypeSys T] [ContractReads K] (R : Realized C P T) (prog : Prog T K)
    (r : Realization T P) (vm : ViewMap) (m : Machine P),
    accepted R.tc R.pr R.prog = true → Accepted prog r.states →
    ViewPremises R.tc R.pr R.prog prog r.states vm → RunsAgree vm R.nodeOf r R.val →
    RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val →
    RealizesCalls R.code R.env prog r → ControlCellsStructural R.code prog r → MembersRealized R.code prog r →
    SuppliedCodeConfined R.code prog r → PathsResolveByStep prog r → WritesNameOnlyLengths prog r →
    LengthFallsWithElements R.code R.env prog r → RowWritesCovered R.code R.env prog r →
    Reaches R.code R.env (Machine.start R.code) m → R.AgreedRun m →
    (∀ n, Reaches R.code R.env n m →
      CoverPositionsKeptAt R.code R.env prog r n ∧ ParametersMissOpenedStatesAt R.code R.env prog r n ∧
        ReferencesHeldAt R.code R.env n ∧ EntryReferentsApartAt R.code prog r n) →
    (∀ n src n', stepAt R.code R.env n src = some n' → Reaches R.code R.env n' m → AnswersHoldAt R.code R.env r n) →
    ArgumentsStillSelectAt R.code R.env prog r m

end Kernel
