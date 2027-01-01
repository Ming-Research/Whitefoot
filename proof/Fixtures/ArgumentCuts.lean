import Whitefoot.DescribeProof.ReferentVersions.WindowOperands
import Whitefoot.DescribeProof.ReferentVersions.RunCases
import Whitefoot.DescribeProof.ReferentVersions.Trace
import Whitefoot.EntryReturnStatements
import Whitefoot.WindowRecords

/-! # Calling a table operation before any result is available (#2263) -/

namespace ArgumentCuts

open Kernel Kernel.StateProof Kernel.ReferentVersions Kernel.WindowRecords

-- A length entry alone cannot provide the enclosing window. Check the
-- declaration itself, including the argument position skipped by split_off.
example (op : WinOp) (x : String) (i : Nat) (mem : (x, i) ∈ windowRefs op) :
    ∃ r, (x, r) ∈ windowWrites op ∧ r.path = [] ∧ r.suffix = [] ∧
      (r.selection = .whole ∨ ∃ part, r.selection = .window part) :=
  windowRef_written mem

example : (windowRefs .splitOff)[1]? = some ("destination", 2) := by decide

-- The write must belong to this operand. Even a whole write through
-- another parameter cannot justify it.
example (x : String) : ¬ ∃ r, (x, r) ∈ ([] : List (String × RowRegion)) ∧ r.atWindow := by
  simp

example (x other : String) (ne : x ≠ other) :
    ¬ ∃ r, (x, r) ∈ [(other, ({ path := [] } : RowRegion))] ∧ r.atWindow := by
  rintro ⟨r, mem, _⟩
  exact ne (congrArg Prod.fst (List.mem_singleton.mp mem))

example (x : String) :
    ∃ r, (x, r) ∈ [(x, ({ path := [] } : RowRegion))] ∧ r.atWindow :=
  ⟨_, List.mem_cons_self, rfl, rfl, Or.inl rfl⟩

-- A saved alternative must be selected under this valuation.
example (t : TableTarget) (v : SValuation) (memo : List (String × Option Held))
    (off : t.target.selected v memo = false) : t.place v memo = none := by
  simp [TableTarget.place, off]

-- A measure-only declaration and an additional field beyond a saved
-- prefix both lose the justification for reading the complete window.
example : ¬ RowRegion.atWindow { path := [], selection := .measure "len" } := by
  simp [RowRegion.atWindow]

example (d : FormalReads) (t : RefTarget) (empty : t.path = []) :
    ¬ CodePath.tablePrefix ⟨.refParam d.parameter, [.field "other"]⟩ d t := by
  intro aligned
  have pre := aligned.2
  rw [empty] at pre
  change [RStep.field "other"] <+: [] at pre
  cases List.prefix_nil.mp pre

example (d : FormalReads) (t : RefTarget) :
    CodePath.tablePrefix ⟨.refParam d.parameter, []⟩ d t :=
  ⟨rfl, List.nil_prefix⟩

-- The cut uses the original ordinal, even when only the second
-- element of this range was passed to the operation.
example (b : RunBase) (x y : Place) :
    CutPath ⟨.writes, ⟨"p", []⟩⟩ (.range b [x, y] []) [1] y :=
  ⟨rfl, 1, rfl, rfl⟩

example (b : RunBase) (x y : Place) (different : x ≠ y) :
    ¬ CutPath ⟨.writes, ⟨"p", []⟩⟩ (.range b [x, y] []) [0] y := by
  rintro ⟨_, i, eq, selected⟩
  obtain rfl : 0 = i := (List.cons.inj eq).1
  exact different (Option.some.inj selected)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {s : StrandId}
  {g : SourceFn} {body : Body R.BodyTy} {q : SPt} {before after : List (Act (R.setting src))}
  {st : State (R.setting src)} {info : CallInfo (R.setting src)} {a1 : ArrivalAt (R.setting src)}
  {inputs args : SValuation → Prop}

-- The argument of shown_of_window_cuts at #2315 also applies to a Run
-- without a Traced witness or any information about this call's return.
example (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (row : FnRow R w src g body) :
    ∀ point arrival earlier, R.Run src point arrival earlier → point.fn = g.name →
      ∀ q pre info post st a1 (args : SValuation → Prop),
      SymCode.into (R.symbolic src) q = .continuation point pre info post →
      R.stateAt src point = some st → ActsTaken (R.setting src) st pre arrival a1 earlier args →
      ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      WindowCuts body.row (st.applyAll pre) info v a1 :=
  fun _ _ _ run name _ _ _ _ _ _ _ into state taken =>
    row.run_windowCuts h hg run name into state taken

-- The historical callback of #2315 and ReturnWrites.window both have this
-- prefix. Keep the conclusion expanded to check both path equations.
example {ms : List (Machine SourcePt)} {id : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
    (trace : R.Traced src s id ms p a inputs) (name : p.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    (v : SValuation) (admitted : args v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v) :
    ∀ op, (R.setting src).rowOp info.callee = some op →
      ∀ t ∈ (tableCall (st.applyAll before) info op).targets, ∀ d held,
      (st.applyAll before).formal? t.src.root = some d → a1.capture d = some held →
      ∀ z path, t.place v (evalAll (R.setting src) v (st.applyAll before)) = some (z, path) →
        BelowCut body.row d held z path :=
  row.windowCuts h.static hg trace name into state taken v admitted cover

-- #2249 has only the landed prefix and the evaluated arguments.
example {m : Machine SourcePt} {xs : List (Machine SourcePt)} {f : Frame SourcePt}
    (lands : LandsAt w permits src env start received m)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : (SPt.of f.point).fn = g.name)
    (call : ArgumentsAt R src m xs s f q before info after st inputs a1 args) :
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      WindowCuts body.row (st.applyAll before) info v a1 :=
  row.windowCuts lands.toStaticPremises hg call.traced name call.into call.state call.taken

-- The measured path in #2249 supplies existence. Its version induction
-- supplies ValuesAt for the selected function, with no live formal required.
example {m : Machine SourcePt} {xs : List (Machine SourcePt)} {f : Frame SourcePt}
    (h : StaticPremises w permits src env start received)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : (SPt.of f.point).fn = g.name)
    (call : ArgumentsAt R src m xs s f q before info after st inputs a1 args)
    (values : ValuesAt body.row (fun _ => False) (R.symbolic src) (R.derives src)
      (SPt.of f.point) (R.reading src m xs s f) inputs)
    (support : ActsSupport body.row f.readAct st before (R.reading src m xs s f) inputs) :
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ op, (R.setting src).rowOp info.callee = some op →
      ∀ t ∈ (tableCall (st.applyAll before) info op).targets, ∀ z path,
        t.place v (evalAll (R.setting src) v (st.applyAll before)) = some (z, path) →
        (contentValue (evalAll (R.setting src) v (st.applyAll before)) t.before).bind (·.at? path) =
          ownedAt a1.store z :=
  row.windows_agree h hg call.traced name call.into call.state call.taken values support

#print axioms FnRow.windows_agree

end ArgumentCuts
