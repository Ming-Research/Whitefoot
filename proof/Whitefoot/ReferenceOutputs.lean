import Whitefoot.ReferenceLaunchProof

/-! # Which member can owe a binding

Use resolved source names, including the names of declarations and the
destinations of deliveries. Check both computations: the reference flow's
outputs must agree with the bindings the actual member row will hand back.
-/

namespace Kernel
namespace FnReads

/-- Names read on entering this member, including a name used only by
a nested statement. -/
def memberUses (c : FnReads) (m : SoloMember) : List String :=
  match m with
  | .statement _ p | .iteration p => usedRefs c.f [p]

/-- The names used by the actual return row. Each iteration must leave
outside references alone, since two iterations could write that name. -/
def agreesOnOutputs (c : FnReads) (m : SoloMember) : Bool :=
  let names := c.outputs m
  match m with
  | .statement _ p =>
    (posInfo c.f p).any fun pi =>
      boundRefs c.f p pi.here == names && names.all fun r =>
        pi.here.contains r && !r.startsWith copyPrefix
  | .iteration p =>
    (posInfo c.f p).any fun pi => names.isEmpty && (boundRefs c.f (p ++ [0]) pi.header).isEmpty

/-- A name returned by one member is neither used nor returned by any
other. Number the entries even when two statements have the same text. -/
def separateOutputs (c : FnReads) (s : SourceSite) : Bool :=
  s.solo.zipIdx.all fun (m, i) =>
    c.agreesOnOutputs m && s.solo.zipIdx.all fun (other, j) =>
      i == j || (c.outputs m).all fun r =>
        !(c.memberUses other).contains r && !(c.outputs other).contains r

theorem separateOutputs.other {c : FnReads} {s : SourceSite}
    (ok : c.separateOutputs s = true) {i j : Nat} {m other : SoloMember}
    (writer : s.solo[i]? = some m) (sibling : s.solo[j]? = some other) (ne : i ≠ j)
    {r : String} (out : r ∈ c.outputs m) :
    r ∉ c.memberUses other ∧ r ∉ c.outputs other := by
  have atIndex : ∀ (k : Nat) a, s.solo[k]? = some a → (a, k) ∈ s.solo.zipIdx := by
    intro k a eq
    exact List.mk_mem_zipIdx_iff_getElem?.mpr eq
  have one := List.all_eq_true.mp ok (m, i) (atIndex i m writer)
  have two := List.all_eq_true.mp (Bool.and_eq_true_iff.mp one).2 (other, j) (atIndex j other sibling)
  simp only [beq_iff_eq, Bool.or_eq_true, ne, false_or] at two
  simpa using List.all_eq_true.mp two r out

theorem agreesOnOutputs.run {c : FnReads} {first p : SPos}
    (ok : c.agreesOnOutputs (.statement first p) = true) {pi : PosInfo} (info : posInfo c.f p = some pi)
    (fn : String) (inside : Option MemberAt) (starter : ActId) (given : List String) :
    let v := runMember fn c.f inside starter p pi given
    v.bound = c.outputs (.statement first p) ∧
      ∀ r ∈ v.bound, r ∈ pi.here ∧ r.startsWith copyPrefix = false := by
  simp only [agreesOnOutputs, info, Option.any_some, Bool.and_eq_true, beq_iff_eq] at ok
  change boundRefs c.f p pi.here = _ ∧ ∀ r ∈ boundRefs c.f p pi.here, _
  rw [ok.1]
  exact ⟨rfl, fun r mem => by simpa using List.all_eq_true.mp ok.2 r mem⟩

end FnReads

def SiteCode.separateOutputs (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    (FnReads.of c.base.params c.base.source f).separateOutputs s

#print axioms FnReads.separateOutputs.other
#print axioms FnReads.agreesOnOutputs.run

end Kernel

namespace Kernel
namespace RefFlow

/-- The successor before an enclosing member's `next` hides an exit. -/
def resume (w : RefFlow) (s : SourceSite) : Option FlowNode := do
  if s.form != .run then return w.reads.node s.first loopLaunchPhase
  let last ← s.positions.getLast?
  let target ← followingWith w.reads.f.body last
  let next := stmtContinuation posInfo w.reads.f last target
  let called := (posInfo w.reads.f last).any fun pi => callStatement w.reads.prm w.reads.src pi.stmt
  let phase := if next.1 == (last, 1) && !called then runLeavePhase else next.1.2
  return w.reads.node next.1.1 phase

def memberEntry (w : RefFlow) : SoloMember → Option FlowNode
  | .statement _ p => some (w.reads.node p 0)
  | .iteration p => (enterWith w.reads.f.body p 0).map fun a => w.reads.node a.1.1 a.1.2

/-- Check the image of the launching header, not the output of the
first assignment. This check is used both for the actual entry and for
names that must survive a group without a writer. -/
def passesTo (w : RefFlow) (n q : FlowNode) (r : String) : Bool :=
  (w.at_ n r).all fun x =>
    decide ((w.reads.stepAt w.names n).passed r (w.at_ n r) x ∈ w.at_ q r)

theorem passesTo.leaves {w : RefFlow} {n q : FlowNode} {r : String} {now : String → LastBound}
    (pass : w.passesTo n q r = true) (here : (now r).target ∈ w.at_ n r) :
    (w.leaves n now r).target ∈ w.at_ q r :=
  of_decide_eq_true (List.all_eq_true.mp pass _ here)

/-- All possible bindings at a normal exit must be usable at resumption.
A path without an assignment contributes its entering target via allAfter. -/
def exitsTo (w : RefFlow) (m : SoloMember) (q : FlowNode) (r : String) : Bool :=
  w.table.all fun (n, _) =>
    if m.region.isPrefixOf n.1 && (w.reads.flowEdges n).any (fun e => !m.region.isPrefixOf e.1) then
      (w.reads.allAfter n.1 (w.reads.stepAt w.names n) (w.at_ n) (w.at_ n) r).all fun x =>
        decide (x ∈ w.at_ q r)
    else true

theorem exitsTo.binds {w : RefFlow} {m : SoloMember} {q n e : FlowNode} {r : String}
    {now : String → LastBound} (ok : w.exitsTo m q r = true)
    (listed : ∃ row, (n, row) ∈ w.table) (inside : m.region.isPrefixOf n.1 = true)
    (edge : e ∈ w.reads.flowEdges n) (outside : m.region.isPrefixOf e.1 = false)
    (input : (w.reads.stepAt w.names n).Inputs (w.at_ n) (fun x => (now x).target) r)
    (st : Store) (f : Frame SourcePt) : (w.binds n st f now r).target ∈ w.at_ q r := by
  obtain ⟨row, mem⟩ := listed
  have check := List.all_eq_true.mp ok (n, row) mem
  have leave : (w.reads.flowEdges n).any (fun e => !m.region.isPrefixOf e.1) = true :=
    List.any_eq_true.mpr ⟨e, edge, by rw [outside]; rfl⟩
  simp only [inside, leave, Bool.and_self, ↓reduceIte] at check
  rw [binds_target]
  exact of_decide_eq_true (List.all_eq_true.mp check _ (w.reads.after_mem_of_inputs n.1 _ input))

/-- A copied name with no use in a member need not satisfy the input
check there. A name with no writer still has to pass to the continuation. -/
def transfers (w : RefFlow) (s : SourceSite) : Bool :=
  (w.resume s).any fun q =>
    (s.solo.all fun m =>
      (w.memberEntry m).any fun entry =>
        ((w.reads.memberUses m ++ w.reads.outputs m).all (w.passesTo s.launchNode entry)) &&
          (w.reads.outputs m).all (w.exitsTo m q)) &&
    w.names.all fun r =>
      (s.solo.any fun m => (w.reads.outputs m).contains r) || w.passesTo s.launchNode q r

end RefFlow

def SiteCode.transfers (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    let w := RefFlow.of (.of c.base.params c.base.source f)
    w.closed && w.transfers s

#print axioms RefFlow.passesTo.leaves
#print axioms RefFlow.exitsTo.binds

end Kernel
