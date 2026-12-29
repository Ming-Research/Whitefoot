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
