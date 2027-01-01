module

public import Whitefoot.ReferenceLaunchProof

/-! # Which member can owe a binding

Use resolved source names, including the names of declarations and the
destinations of deliveries. Check both computations: the reference flow's
outputs must agree with the bindings the actual member row will hand back.
-/

@[expose] public section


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

/-- An iteration hands back no reference. -/
theorem agreesOnOutputs.loop {c : FnReads} {p : SPos} (ok : c.agreesOnOutputs (.iteration p) = true) :
    c.outputs (.iteration p) = [] ∧ ∀ pi, posInfo c.f p = some pi → boundRefs c.f (p ++ [0]) pi.header = [] := by
  unfold agreesOnOutputs at ok
  dsimp only at ok
  obtain ⟨pi, info, test⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨names, bound⟩ := Bool.and_eq_true_iff.mp test
  refine ⟨List.isEmpty_iff.mp names, fun other eq => ?_⟩
  cases Option.some.inj (info.symm.trans eq)
  exact List.isEmpty_iff.mp bound

end FnReads

def SiteCode.separateOutputs (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    (FnReads.of c.base.params c.base.source f).separateOutputs s

#print axioms FnReads.separateOutputs.other
#print axioms FnReads.agreesOnOutputs.run
#print axioms FnReads.agreesOnOutputs.loop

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

def leavesRegion (w : RefFlow) (m : SoloMember) (n : FlowNode) : Bool :=
  m.region.isPrefixOf n.1 && (w.reads.flowEdges n).any fun e => !m.region.isPrefixOf e.1

/-- A promised delivery cannot select storage declared by the member.
For an ordinary binding, check the same list that populates seenNames,
excluding the reference variables that the member keeps privately. -/
def outsideRoot (w : RefFlow) (m : SoloMember) (x : BoundTarget) : Bool :=
  x.place.any fun q =>
    match q.place.root with
    | .binding name =>
      !(declaredInside m w.reads.f).contains name &&
      !(w.reads.memberUses m).contains name && !(w.reads.outputs m).contains name &&
      (posInfo w.reads.f m.region).any fun pi =>
        (namesOutside w.reads.f m.region pi.here).contains name
    | .refParam _ | .constant _ | .state _ => true

/-- All possible bindings at a normal exit must be usable at resumption.
A path without an assignment contributes its entering target via allAfter.
Require a nonempty output at some exit as well, so a missing member in
the table cannot pass by omission. -/
def exitsTo (w : RefFlow) (m : SoloMember) (q : FlowNode) (r : String) : Bool :=
  let outputs := fun (n : FlowNode) => w.reads.allAfter n.1 (w.reads.stepAt w.names n) false (w.at_ n) (w.at_ n) r
  w.names.contains r && (w.table.any fun (n, _) => w.leavesRegion m n && !(outputs n).isEmpty) &&
    w.table.all fun (n, _) =>
      if w.leavesRegion m n then (outputs n).all fun x => decide (x ∈ w.at_ q r) && w.outsideRoot m x
      else true

theorem exitsTo.binds {w : RefFlow} {m : SoloMember} {q n e : FlowNode} {r : String}
    {now : String → LastBound} (ok : w.exitsTo m q r = true)
    (listed : ∃ row, (n, row) ∈ w.table) (inside : m.region.isPrefixOf n.1 = true)
    (edge : e ∈ w.reads.flowEdges n) (outside : m.region.isPrefixOf e.1 = false)
    (input : (w.reads.stepAt w.names n).Inputs (through? w.reads.f n.1) (w.at_ n) (fun x => (now x).target) r)
    (st : Store) (f : Frame SourcePt) :
    (w.binds n st f now r).target ∈ w.at_ q r ∧ w.outsideRoot m (w.binds n st f now r).target = true := by
  obtain ⟨row, mem⟩ := listed
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (n, row) mem
  have leave : (w.reads.flowEdges n).any (fun e => !m.region.isPrefixOf e.1) = true :=
    List.any_eq_true.mpr ⟨e, edge, by rw [outside]; rfl⟩
  simp only [leavesRegion, inside, leave, Bool.and_self, ↓reduceIte] at check
  rw [binds_target]
  have result := List.all_eq_true.mp check _ (w.reads.after_mem_of_inputs n.1 _ false input)
  obtain ⟨target, root⟩ := Bool.and_eq_true_iff.mp result
  exact ⟨of_decide_eq_true target, root⟩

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

namespace Kernel

theorem outerNames.lookup_of_mem {r : String} {names : List String} (mem : r ∈ names)
    (inside : Option MemberAt) (starter : ActId) :
    (outerNames inside starter names).lookup r = some (homeIn inside starter r) := by
  induction names with
  | nil => cases mem
  | cons n ns ih =>
    by_cases same : r = n
    · subst n
      simp [outerNames, homeIn]
    · have tail := ih ((List.mem_cons.mp mem).resolve_left same)
      unfold outerNames
      rw [List.map_cons, List.lookup]
      split
      · rename_i eq
        first | exact (same (eq_of_beq eq)).elim | exact (same (eq_of_beq eq).symm).elim
      · exact tail

theorem outerNames.lookup_none {r : String} {names : List String} (absent : r ∉ names)
    (inside : Option MemberAt) (starter : ActId) : (outerNames inside starter names).lookup r = none := by
  induction names with
  | nil => rfl
  | cons n ns ih =>
    have other : r ≠ n := fun same => absent (same ▸ List.mem_cons_self)
    have tail := ih fun mem => absent (List.mem_cons_of_mem _ mem)
    unfold outerNames
    rw [List.map_cons, List.lookup]
    split
    · rename_i eq
      first | exact (other (eq_of_beq eq)).elim | exact (other (eq_of_beq eq).symm).elim
    · exact tail

/-- Whether a member declares the variable: it is none of the names that the
member reads where it was launched. -/
def FnReads.hides (c : FnReads) (m : SoloMember) (r : String) : Bool :=
  match m with
  | .statement _ p => (posInfo c.f p).any fun pi => !(namesOutside c.f p pi.here).contains r
  | .iteration q => (posInfo c.f q).any fun pi =>
      !(namesOutside c.f (q ++ [0]) (pi.header.filter (· != loopBinder pi.stmt q))).contains r

/-- For an output bound by the enclosing member, the inner row uses
that member's activation even if the name has an older outer owner. -/
theorem FnReads.agreesOnOutputs.direct {c : FnReads} {first p : SPos}
    (ok : c.agreesOnOutputs (.statement first p) = true) {pi : PosInfo} (info : posInfo c.f p = some pi)
    (fn : String) (inside : Option MemberAt) (starter own : ActId) (given : List String)
    {r : String} (out : r ∈ c.outputs (.statement first p))
    (parent : ∀ v, inside = some v → v.home starter r = starter) :
    let v := runMember fn c.f inside starter p pi given
    v.owner own r = starter ∧ r ∈ v.bound ∧ (Place.binding own r).outsideCopies = true := by
  obtain ⟨names, valid⟩ := FnReads.agreesOnOutputs.run ok info fn inside starter given
  have bound : r ∈ (runMember fn c.f inside starter p pi given).bound := by rw [names]; exact out
  obtain ⟨mem, plain⟩ := valid r bound
  refine ⟨?_, bound, by simp [Place.outsideCopies, Place.binding, plain]⟩
  change ((outerNames inside starter pi.here).lookup r).getD own = starter
  rw [outerNames.lookup_of_mem mem]
  cases inside with
  | none => rfl
  | some v =>
    simp [homeIn, parent v rfl]

namespace FnReads

/-- All ordinary and block formations available at any phase of p. -/
def possibleForms (c : FnReads) (p : SPos) : List (String × Formation) :=
  ((c.formsAt p).toList.map fun (x, t) => (x, Formation.ordinary t)) ++ c.blockForms p

theorem possibleForms.lookup {c : FnReads} {p : SPos} {names : List String}
    {phase : Nat} {r : String} {t : Formation}
    (found : (c.stepAt names (p, phase)).forms.lookup r = some t) :
    (r, t) ∈ c.possibleForms p := by
  obtain ⟨_, mem, rfl⟩ := RefFlow.lookup_mem found
  unfold stepAt at mem
  dsimp only at mem
  have present := (List.mem_filter.mp mem).1
  unfold possibleForms
  by_cases first : phase = 0
  · simpa [first] using present
  · simp only [first, ↓reduceIte, List.nil_append] at present
    split at present
    · exact List.mem_append_right _ present
    · cases present

/-- Resolve uses again at each statement's own scope. Also check exactly
the group of names that a nested preparatory row passes to readRefs.
At the entry of a run member, siteAt excludes the enclosing run itself. -/
def untouched (c : FnReads) (sites : List SourceSite) (m : SoloMember) (r : String) : Bool :=
  (!(c.memberUses m).contains r && !(c.outputs m).contains r) &&
    ((m.positions c.f).all (fun p =>
      !(usedRefs c.f [p]).contains r &&
      (c.possibleForms p).all fun e => e.2.base?.bind (through? c.f p) != some r) &&
    sites.all fun s => s.fn != c.f.name || !m.region.isPrefixOf s.first ||
      (s.form == .run && m.region == s.first) || !(usedRefs c.f s.positions).contains r)

theorem untouched.at_position {c : FnReads} {sites : List SourceSite} {m : SoloMember}
    {r : String} (safe : c.untouched sites m r = true) {p : SPos} (pos : p ∈ m.positions c.f) :
    r ∉ usedRefs c.f [p] ∧
    ∀ names phase dest t, (c.stepAt names (p, phase)).forms.lookup dest = some t →
      t.base?.bind (through? c.f p) ≠ some r := by
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).2).1
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all p pos)
  refine ⟨fun mem => ?_, ?_⟩
  · have no := h.1
    rw [List.contains_iff_mem.mpr mem] at no
    exact Bool.false_ne_true no
  · intro names phase dest t found
    exact bne_iff_ne.mp (List.all_eq_true.mp h.2 _ (possibleForms.lookup found))

/-- A group inside the member does not hand this name to its members. -/
theorem untouched.site {c : FnReads} {sites : List SourceSite} {m : SoloMember}
    {r : String} (safe : c.untouched sites m r = true) {s : SourceSite} (mem : s ∈ sites)
    (name : s.fn = c.f.name) (within : m.region <+: s.first) (nested : s.form = .run → m.region ≠ s.first) :
    r ∉ usedRefs c.f s.positions := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).2).2 s mem
  have own : (s.form == .run && m.region == s.first) = false := by
    cases form : s.form == .run with
    | false => rfl
    | true => exact beq_eq_false_iff_ne.mpr (nested (eq_of_beq form))
  simpa [name, List.isPrefixOf_iff_prefix.mpr within, own] using check

theorem untouched.in_member {c : FnReads} {sites : List SourceSite} {first p : SPos}
    {r : String} (safe : c.untouched sites (.statement first p) r = true)
    (ok : c.agreesOnOutputs (.statement first p) = true) {pi : PosInfo} (info : posInfo c.f p = some pi)
    (fn : String) (inside : Option MemberAt) (starter : ActId) (given : List String) :
    let v := runMember fn c.f inside starter p pi given
    v.keeps r = false ∧ r ∉ v.bound := by
  have unused := (Bool.and_eq_true_iff.mp safe).1
  have noUse : r ∉ usedRefs c.f [p] := by
    simpa [memberUses] using (Bool.and_eq_true_iff.mp unused).1
  have noReturn : r ∉ (runMember fn c.f inside starter p pi given).bound := by
    rw [(FnReads.agreesOnOutputs.run ok info fn inside starter given).1]
    simpa using (Bool.and_eq_true_iff.mp unused).2
  refine ⟨?_, noReturn⟩
  have notGiven : r ∉ (runMember fn c.f inside starter p pi given).given := by
    simp [runMember, noUse]
  simp [MemberAt.keeps, notGiven, noReturn]

def siblingCopies (c : FnReads) (sites : List SourceSite) (s : SourceSite) : Bool :=
  s.solo.zipIdx.all fun (m, i) => s.solo.zipIdx.all fun (other, j) =>
    i == j || (c.outputs m).all (c.untouched sites other)

theorem siblingCopies.unused {c : FnReads} {sites : List SourceSite} {s : SourceSite}
    (ok : c.siblingCopies sites s = true) {i j : Nat} {m other : SoloMember}
    (writer : s.solo[i]? = some m) (sibling : s.solo[j]? = some other) (ne : i ≠ j)
    {r : String} (out : r ∈ c.outputs m) : c.untouched sites other r = true := by
  have one := List.all_eq_true.mp ok (m, i) (List.mk_mem_zipIdx_iff_getElem?.mpr writer)
  have two := List.all_eq_true.mp one (other, j) (List.mk_mem_zipIdx_iff_getElem?.mpr sibling)
  simp only [beq_iff_eq, Bool.or_eq_true, ne, false_or] at two
  exact List.all_eq_true.mp two r out

end FnReads

def SiteCode.siblingCopies (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    (FnReads.of c.base.params c.base.source f).siblingCopies c.sites s

#print axioms FnReads.agreesOnOutputs.direct
#print axioms FnReads.untouched.at_position
#print axioms FnReads.untouched.site
#print axioms FnReads.untouched.in_member
#print axioms FnReads.siblingCopies.unused

end Kernel

namespace Kernel.RefFlow

variable {w : RefFlow} {s : SourceSite} {m : SoloMember} {r : String} {q n e : FlowNode}

/-- Read both sides of the source check for this particular output. -/
theorem transfers.writer (ok : w.transfers s = true) (member : m ∈ s.solo)
    (out : r ∈ w.reads.outputs m) :
    ∃ entry resume, w.memberEntry m = some entry ∧ w.resume s = some resume ∧
      w.passesTo s.launchNode entry r = true ∧ w.exitsTo m resume r = true := by
  unfold transfers at ok
  cases after : w.resume s with
  | none => simp [after] at ok
  | some resume =>
    simp only [after, Option.any_some, Bool.and_eq_true] at ok
    have one := List.all_eq_true.mp ok.1 m member
    cases start : w.memberEntry m with
    | none => simp [start] at one
    | some entry =>
      simp only [start, Option.any_some, Bool.and_eq_true] at one
      exact ⟨entry, resume, rfl, rfl, List.all_eq_true.mp one.1 r (List.mem_append_right _ out),
        List.all_eq_true.mp one.2 r out⟩

private theorem same_entry (named : w.names.contains r = false) (x y : FlowNode) :
    w.at_ x r = w.at_ y r := by
  unfold at_
  rw [named]
  rfl

/-- A name with no writer, including a name outside the finite table,
passes directly to the continuation. -/
theorem transfers.unchanged (ok : w.transfers s = true) (after : w.resume s = some q)
    (noWriter : ∀ m ∈ s.solo, r ∉ w.reads.outputs m) {now : String → LastBound}
    (here : (now r).target ∈ w.at_ s.launchNode r) :
    (w.leaves s.launchNode now r).target ∈ w.at_ q r := by
  cases named : w.names.contains r with
  | false =>
    unfold leaves
    rw [passed_other named]
    rw [same_entry named q s.launchNode]
    exact here
  | true =>
    simp only [transfers, after, Option.any_some, Bool.and_eq_true] at ok
    have one := List.all_eq_true.mp ok.2 r (List.mem_of_elem_eq_true named)
    have empty : (s.solo.any fun m => (w.reads.outputs m).contains r) = false :=
      List.any_eq_false.mpr fun m mem => by simp [noWriter m mem]
    rw [empty, Bool.false_or] at one
    exact passesTo.leaves one here

/-- Presence of the output in the inputs suffices to locate the exit
row. No witness of a table entry is required from the caller. -/
theorem exitsTo.at_edge (ok : w.exitsTo m q r = true)
    (inside : m.region.isPrefixOf n.1 = true) (edge : e ∈ w.reads.flowEdges n)
    (outside : m.region.isPrefixOf e.1 = false) {now : String → LastBound}
    (input : (w.reads.stepAt w.names n).Inputs (through? w.reads.f n.1) (w.at_ n) (fun x => (now x).target) r)
    (st : Store) (f : Frame SourcePt) :
    (w.binds n st f now r).target ∈ w.at_ q r ∧ w.outsideRoot m (w.binds n st f now r).target = true := by
  have named := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  cases row : w.table.lookup n with
  | none =>
    have present := input.present
    unfold at_ at present
    rw [named, row] at present
    cases present
  | some v =>
    obtain ⟨_, mem, rfl⟩ := lookup_mem row
    exact exitsTo.binds ok ⟨v, mem⟩ inside edge outside input st f

#print axioms transfers.writer
#print axioms transfers.unchanged
#print axioms exitsTo.at_edge

end Kernel.RefFlow

namespace Kernel

/-- Resolve an allowed binding root in a run member. The target's home
is inherited from the starter, even when the starter is itself a member. -/
theorem RefFlow.outsideRoot.home {w : RefFlow} {first p : SPos} {pi : PosInfo}
    {x : BoundTarget} {q : TargetPlace} {name : String}
    (allowed : w.outsideRoot (.statement first p) x = true)
    (target : x.place = some q) (root : q.place.root = .binding name)
    (ok : w.reads.agreesOnOutputs (.statement first p) = true)
    (info : posInfo w.reads.f p = some pi)
    (fn : String) (inside : Option MemberAt) (starter own : ActId) (given : List String) :
    (runMember fn w.reads.f inside starter p pi given).home own name = homeIn inside starter name := by
  simp only [outsideRoot, target, Option.any_some, root, Bool.and_eq_true, Bool.not_eq_true'] at allowed
  obtain ⟨⟨⟨_, unused⟩, unbound⟩, outside⟩ := allowed
  change (posInfo w.reads.f p).any _ = true at outside
  rw [info, Option.any_some] at outside
  change (namesOutside w.reads.f p pi.here).contains name = true at outside
  have seen := outerNames.lookup_of_mem (List.mem_of_elem_eq_true outside) inside starter
  have bound := (FnReads.agreesOnOutputs.run ok info fn inside starter given).1
  have kept : (runMember fn w.reads.f inside starter p pi given).keeps name = false := by
    unfold MemberAt.keeps
    rw [bound, unbound]
    have notUsed : name ∉ usedRefs w.reads.f [p] := by simpa [FnReads.memberUses] using unused
    simp [runMember, notUsed]
  unfold MemberAt.home
  rw [kept, ite_eq_right (by decide)]
  change ((outerNames inside starter (namesOutside w.reads.f p pi.here)).lookup name).getD own = _
  rw [seen]
  rfl

/-- A target that the exit check allows is one that the ledger hands back. -/
theorem RefFlow.outsideRoot.targets {w : RefFlow} {first p : SPos} {pi : PosInfo} {x : BoundTarget}
    (allowed : w.outsideRoot (.statement first p) x = true)
    (ok : w.reads.agreesOnOutputs (.statement first p) = true)
    (info : posInfo w.reads.f p = some pi)
    (fn : String) (inside : Option MemberAt) (starter : ActId) (given : List String) :
    (runMember fn w.reads.f inside starter p pi given).targetsOutside x = true := by
  unfold MemberAt.targetsOutside
  cases target : x.place with
  | none => simp [outsideRoot, target] at allowed
  | some q =>
    rw [Option.any_some]
    cases root : q.place.root with
    | refParam | constant | state => rfl
    | binding name =>
      simp only [outsideRoot, target, Option.any_some, root, Bool.and_eq_true, Bool.not_eq_true'] at allowed
      obtain ⟨⟨⟨_, unused⟩, unbound⟩, outside⟩ := allowed
      change (posInfo w.reads.f p).any _ = true at outside
      rw [info, Option.any_some] at outside
      change (namesOutside w.reads.f p pi.here).contains name = true at outside
      have seen := outerNames.lookup_of_mem (List.mem_of_elem_eq_true outside) inside starter
      have bound := (FnReads.agreesOnOutputs.run ok info fn inside starter given).1
      have kept : (runMember fn w.reads.f inside starter p pi given).keeps name = false := by
        unfold MemberAt.keeps
        rw [bound, unbound]
        have notUsed : name ∉ usedRefs w.reads.f [p] := by simpa [FnReads.memberUses] using unused
        simp [runMember, notUsed]
      change (!(runMember fn w.reads.f inside starter p pi given).keeps name &&
        ((outerNames inside starter (namesOutside w.reads.f p pi.here)).lookup name).isSome) = true
      rw [kept, seen]
      rfl

#print axioms RefFlow.outsideRoot.home
#print axioms RefFlow.outsideRoot.targets

end Kernel

namespace Kernel

/-- The raw record of an unused sibling copy is kept across these
positions. No binding of that name changes it, and no loop whose header
one of them passes carries the name. -/
def FnReads.copyStable (c : FnReads) (m : SoloMember) (r : String) : Bool :=
  (m.positions c.f).all fun p =>
    ((c.possibleForms p).all fun e => e.1 != r) &&
      ((c.headerAt (p, 0)).all (fun q => !(c.carried q).contains r) &&
        (c.headerAt (p, 1)).all fun q => !(c.carried q).contains r)

theorem FnReads.copyStable.step {c : FnReads} {m : SoloMember} {r : String}
    (stable : c.copyStable m r = true) {p : SPos} (mem : p ∈ m.positions c.f)
    (names : List String) (ph : Nat) :
    (∀ value, (c.stepAt names (p, ph)).forms.lookup r ≠ some value) ∧
    ∀ all x, (c.stepAt names (p, ph)).passed r all x = x := by
  have checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stable p mem)
  obtain ⟨zero, later⟩ := Bool.and_eq_true_iff.mp checked.2
  constructor
  · intro value eq
    have ne : r ≠ r := bne_iff_ne.mp (List.all_eq_true.mp checked.1 _ (possibleForms.lookup eq))
    exact ne rfl
  · have quiet : ∀ q, c.headerAt (p, ph) = some q → r ∉ c.carried q := by
      intro q head
      by_cases first : ph = 0
      · subst ph
        rw [head] at zero
        simpa using zero
      by_cases last : ph = 4
      · subst ph
        simp [headerAt] at head
      · have same : c.headerAt (p, ph) = c.headerAt (p, 1) := by simp [headerAt, first, last]
        rw [← same, head] at later
        simpa using later
    intro all x
    unfold FlowStep.passed stepAt
    cases head : c.headerAt (p, ph) with
    | none => rfl
    | some q => simp [quiet q head]

/-! ## A member of a group nested in a member -/

theorem SoloMember.positions_mono {m inner : SoloMember} {f : SourceFn}
    (sub : m.region <+: inner.region) {p : SPos} (mem : p ∈ inner.positions f) : p ∈ m.positions f := by
  obtain ⟨here, within⟩ := List.mem_filter.mp mem
  exact List.mem_filter.mpr ⟨here,
    List.isPrefixOf_iff_prefix.mpr (sub.trans (List.isPrefixOf_iff_prefix.mp within))⟩

theorem FnReads.copyStable.nested {c : FnReads} {m inner : SoloMember} {r : String}
    (stable : c.copyStable m r = true) (sub : m.region <+: inner.region) : c.copyStable inner r = true :=
  List.all_eq_true.mpr fun p mem => List.all_eq_true.mp stable p (SoloMember.positions_mono sub mem)

theorem FnReads.untouched.nested {c : FnReads} {sites : List SourceSite} {m inner : SoloMember} {r : String}
    (safe : c.untouched sites m r = true) (stable : c.copyStable m r = true)
    (sub : m.region <+: inner.region) (uses : r ∉ c.memberUses inner) : c.untouched sites inner r = true := by
  have quiet : r ∉ c.outputs inner := by
    intro mem
    obtain ⟨p, pos, made⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp mem)
    have check := List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stable p (SoloMember.positions_mono sub pos))).1
    cases forms : c.formsAt p with
    | none => simp [forms] at made
    | some pair =>
      obtain ⟨x, t⟩ := pair
      simp only [forms, Option.bind_some] at made
      split at made
      · cases Option.some.inj made
        have ne := check (r, .ordinary t) (List.mem_append_left _ (by simp [forms]))
        simp at ne
      · cases made
  obtain ⟨places, groups⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).2
  refine Bool.and_eq_true_iff.mpr ⟨by simp [uses, quiet], Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr fun p mem => List.all_eq_true.mp places p (SoloMember.positions_mono sub mem),
      List.all_eq_true.mpr fun s mem => ?_⟩⟩
  by_cases name : s.fn = c.f.name
  · by_cases within : inner.region <+: s.first
    · by_cases own : s.form = .run ∧ inner.region = s.first
      · simp [own.1, own.2]
      · have apart := untouched.site safe mem name (sub.trans within) (by
          intro form same
          exact own ⟨form, List.IsPrefix.eq_of_length_le within (by rw [← same]; exact sub.length_le)⟩)
        simp [apart]
    · have no : inner.region.isPrefixOf s.first = false := by
        cases h : inner.region.isPrefixOf s.first with
        | false => rfl
        | true => exact (within (List.isPrefixOf_iff_prefix.mp h)).elim
      simp [no]
  · simp [name]

/-- Classify every name at each entry, including those with no use there.
A name that cannot pass the entry table must be unused throughout this
member. -/
def RefFlow.entryCopies (w : RefFlow) (sites : List SourceSite) (s : SourceSite) : Bool :=
  s.solo.all fun m => (w.memberEntry m).any fun entry =>
    w.names.all fun r => w.passesTo s.launchNode entry r ||
      (w.reads.untouched sites m r && w.reads.copyStable m r)

def SiteCode.entryCopies (c : SiteCode) : Bool :=
  c.sites.all fun s => (c.base.source.fn? s.fn).any fun f =>
    (RefFlow.of (.of c.base.params c.base.source f)).entryCopies c.sites s

theorem RefFlow.entryCopies.classify {w : RefFlow} {sites : List SourceSite}
    {s : SourceSite} {member : SoloMember} {entry : FlowNode} {name : String}
    {now : String → LastBound} (check : w.entryCopies sites s = true)
    (mem : member ∈ s.solo) (start : w.memberEntry member = some entry)
    (here : (now name).target ∈ w.at_ s.launchNode name) :
    (w.leaves s.launchNode now name).target ∈ w.at_ entry name ∨
      w.reads.untouched sites member name = true ∧ w.reads.copyStable member name = true := by
  cases named : w.names.contains name with
  | false =>
    left
    unfold leaves
    rw [passed_other named]
    simpa only [at_, named, Bool.false_eq_true, ↓reduceIte] using here
  | true =>
    have all := List.all_eq_true.mp check member mem
    rw [start, Option.any_some] at all
    have one := List.all_eq_true.mp all name (List.mem_of_elem_eq_true named)
    rw [Bool.or_eq_true] at one
    rcases one with pass | unused
    · exact .inl (passesTo.leaves pass here)
    · right
      exact Bool.and_eq_true_iff.mp unused

#print axioms FnReads.copyStable.step
#print axioms FnReads.untouched.nested
#print axioms RefFlow.entryCopies.classify

end Kernel
