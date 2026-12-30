import Fixtures.InPlaceEnds
import Whitefoot.DescribeProof.Expressions.Atoms
import Whitefoot.DescribeProof.Expressions.EdgeTypes

/-!
# Key sets at a binding read before or after a call (#2182)

Both targets use a reference to a whole root as their index. In the second
row the call leaves a different state before the target is located [SET-1].
The two applications below use the transfer that contains the read.
-/

namespace BindingKeyReads

open Kernel Fixture

def program (rhs : String) : String :=
  DeclaredPlaces.program "" ["  let xs = array_filled::<u64, 3>(value: 0_u64);",
    "  let i = 1_u64;", "  let r = &i;", "  set xs[r^] = " ++ rhs ++ ";", "  let y = xs[1_u64];"]

/-- Whether the continuation reads the binding, and for each transfer
reading it, whether the transfer begins with more nodes than the statement
and the binding has a version at the read. -/
def observed (rhs : String) : Option (Bool × List (Bool × Bool)) := do
  let tree ← DeclaredPlaces.treeOf (program rhs)
  let src := readSource tree
  let f ← src.fn? "main"
  let pt : SourcePt := { fn := f.name, pos := [3] }
  let sp := InPlaceResults.reading tree
  let (_, rd, _, _, _) ← (rowReads InPlaceResults.params sp src f pt).head?
  let r ← rd.names.lookup "r"
  let i ← rd.names.lookup "i"
  guard (rd.referent r == some i)
  let c := srcCode InPlaceResults.params sp src
  let p := SPt.of pt
  let initial ← (statesOf c srcDerives).lookup p
  let hits := (c.transfers srcDerives).flatMap fun (q, state, acts) =>
    match state with
    | none => []
    | some st =>
      if q != p then [] else
      (st.walkActs acts).filterMap fun
        | (at_, .read _ root []) =>
          if root == r then some (decide (initial.nodes.length < st.nodes.length), (at_.rootVer r).isSome) else none
        | _ => none
  return ((InPlaceEnds.readAfter c p).contains r, hits)

#guard observed "3_u64" == some (false, [(false, true)])
#guard observed "wrapped(a: 1_u64, b: 2_u64)" == some (true, [(true, true)])

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}

/-- The key equality at the prefix immediately before a binding read. -/
def AtRead (R : Reader) (src : SourceProgram) (f : Frame SourcePt) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  ∀ (pre : List (Act (R.setting src))) (name r : String) (rest : List (Act (R.setting src))),
    (SPt.of f.point, some st, pre ++ .read name r [] :: rest) ∈ (R.symbolic src).transfers (R.derives src) →
  ∀ b out, ActsTaken (R.setting src) st pre a b inputs out →
  ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) b v →
  ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ tree rd fuel q w,
    (tree, rd, fuel, q, w) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
  ∀ root p h, rd.referent r = some root → b.place r = some p →
    (R.setting src).refValid b.history p.root = true → b.store.get? p = some h →
    formalValid (st.applyAll pre) b root = true → h.selectors = rootKeys (st.applyAll pre) b root

variable (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
  (keys : KeepsRootKeys R src env start m prior)

include accepts reads laws keys

theorem at_origin {st a inputs} (origin : EdgeFrom R src m prior s f st a inputs) :
    AtRead R src f st a inputs := by
  intro pre name r rest transfer b out taken v holds covers fn found tree rd fuel q w listed root p h known place
    valid stored formal
  have edge : OnEdge R src m prior s f [.read name r []] (st.applyAll pre) b out :=
    ⟨st, a, pre, rest, inputs, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using transfer,
      rfl, origin, taken⟩
  have formed := (edge.formed accepts reads laws).2
  simp only [State.actsFormed, Bool.and_true, Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨ver, version⟩ := DescribeProof.version_of_captured formed.1.2
  exact keys s f st a inputs origin _ pre _ transfer rfl b out taken v holds covers fn found tree rd fuel q w listed
    r root p h known place valid stored (by rw [version]; rfl) formal

theorem point {st inputs} (state : R.stateAt src (SPt.of f.point) = some st)
    (standing : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs) :
    AtRead R src f st (R.reading src m prior s f) inputs :=
  at_origin (s := s) accepts reads laws keys (.point st inputs state standing)

theorem called {q before after info st inputs args a1 targs own r}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (standing : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (taken : ActsTaken (R.setting src) st before (R.reading src m prior s f) a1 inputs args)
    (call : CalledInPlace R src m s f info.callee targs a1.store own r)
    (valid : ValidAs m s f.readAct own (st.applyAll before) a1) (owned : info.refs = []) :
    let b := { a1 with history := R.history src (m.afterRow s a1.store own).trace }
    AtRead R src f (callContinuation (R.setting src) (st.applyAll before) info) b
      (FromCall (st.applyAll before) info a1 b (.owned r) args) :=
  at_origin (s := s) accepts reads laws keys
    (.called q before after info st inputs args a1 targs own r into state standing taken call valid owned)

end BindingKeyReads
