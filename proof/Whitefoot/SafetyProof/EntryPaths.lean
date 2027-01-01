module

public import Whitefoot.SafetyProof.StarterPremise
public import Whitefoot.SafetyProof.LaunchBindings
public import Whitefoot.OwnProofs.StateLanding

/-! # The way from a launch to its members' nodes

A reference a member goes through on entry is valid at the launch
(`EntryCarries`). Here that is a fact of the program's code and bodies, with no
machine in it: `EntryKept`. It follows from the shape of the bodies' graphs. If
a walk leads from the launch's node to the member's and no node it leaves binds
the reference, the reference was valid where the walk began (`Unbound.valid`).

`EntryWays` asks for these walks. The reader's bodies and the map of points to
their nodes are fields of an abstract reader, so the walks are owed by whoever
relates them to the source (#2448). -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

section Walks

variable {Ty : Type} [DecidableEq Ty]

/-- A walk along a body's edges to node `l`. No node it leaves binds `x`. -/
inductive Unbound (b : Body Ty) (x : String) (l : Nat) : Nat → Prop
  | here : Unbound b x l l
  | along {j k : Nat} {node : Node Ty} (stands : b.nodes[j]? = some node)
      (free : x ∉ node.evs.flatMap refWrites) (edge : k ∈ node.succ ∨ node.back = some k)
      (rest : Unbound b x l k) : Unbound b x l j

/-- A reference valid on entry to the end of such a walk is valid on entry to
its beginning. -/
theorem Unbound.valid {tc : TypeCells Ty} {ask : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn : Nat} {b : Body Ty} {x : String} {l j : Nat} (clean : accepted tc ask prog = true)
    (formed : programFormed tc ask prog = true) (hb : prog[fn]? = some b) (walk : Unbound b x l j)
    {last : Node Ty} (stands : b.nodes[l]? = some last) {a : AState Ty}
    (input : (analyzeBody tc (ask fn) b).pass.ins[l]? = some (some a)) {h : Holder Ty}
    (found : a.holders.find? (·.name == x) = some h) (valid : h.invalid = none) :
    ∃ (first : Node Ty) (s : AState Ty) (g : Holder Ty), b.nodes[j]? = some first ∧
      (analyzeBody tc (ask fn) b).pass.ins[j]? = some (some s) ∧
      s.holders.find? (·.name == x) = some g ∧ g.invalid = none := by
  obtain ⟨extra, pass⟩ := Joins.final_pass clean formed hb
  induction walk with
  | here => exact ⟨last, a, h, stands, input, found, valid⟩
  | @along j k node hn free edge _ ih =>
    obtain ⟨_, s, g, _, ins, look, ok⟩ := ih
    have hj := (List.getElem?_eq_some_iff.mp hn).1
    have rows := pass.atNode hj
    have left : ((analyzeBody tc (ask fn) b).pass.outs[j]?).bind id =
        some (Joins.output tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 := by
      rw [rows.after]
      rfl
    obtain ⟨z, hz, same, good, _⟩ := StateLanding.transfer_has
      (Joins.edge_transfer pass formed hb hn edge left ins) (List.mem_of_find?_eq_some look) ok
    have name : z.name = x := same.trans (by simpa using List.find?_some look)
    simp only [Joins.output, Joins.passEvents_fst, hn, Option.getD_some] at hz
    have there := EntryHolder.earlier_of_unbound _ node.evs (by rw [name]; exact free) good hz
    refine ⟨node, _, z, hn, rows.before, ?_, good⟩
    rw [← name]
    exact (pass.goodAt hj).1.holders.lookup there

end Walks

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- What `K` says of each reference a member goes through at its first point,
for every launch the code writes. No machine is named. -/
def AtEntries (w : Witness R) (src : SourceProgram) (K : SourcePt → SourcePt → String → Prop) : Prop :=
  ∀ s pt act es cs q, (R.code src).siteAt pt = some s →
    siteRow (R.code src).base.params (R.code src).base.source s pt act = .finish (.overlap es cs q) →
    ∀ e ∈ es, ∀ x ∈ pt.refs.map Prod.fst, ∀ c a place, Uses w src e.1 c a place x → K pt e.1 x

/-- Each such reference is valid on entry to the launch's node. -/
def EntryKept (w : Witness R) (src : SourceProgram) : Prop := AtEntries w src fun pt _ x => ValidAt w src pt x

/-- A walk leads from the launch's node to the member's in one body, and no node
it leaves binds the reference. -/
def EntryWays (w : Witness R) (src : SourceProgram) : Prop :=
  AtEntries w src fun pt first x => ∃ fn i j body, w.nodeOf pt = some (fn, i) ∧ w.nodeOf first = some (fn, j) ∧
    (R.bodies src)[fn]? = some body ∧ Unbound body x j i

theorem entryKept (owned : accepted (R.cells src) (R.answers src) (R.bodies src) = true)
    (formed : programFormed (R.cells src) (R.answers src) (R.bodies src) = true) (ways : EntryWays w src) :
    EntryKept w src := by
  intro s pt act es cs q site row e mem x saved c a place use
  obtain ⟨fn, i, j, body, atLaunch, atFirst, hb, walk⟩ := ways s pt act es cs q site row e mem x saved c a place use
  obtain ⟨⟨f, l, body', node, _, stands, hb', hn, _, _, _, input⟩, holder, ok⟩ := use
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atFirst.symm.trans stands))
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  obtain ⟨h, _, found, valid⟩ := checkedHolder c a place x holder ok
  have ins : (analyzeBody (R.cells src) (R.answers src fn) body).pass.ins[j]? = some (some a) := by
    cases at_ : (analyzeBody (R.cells src) (R.answers src fn) body).pass.ins[j]? with
    | none => rw [at_] at input; cases input
    | some o =>
      rw [at_] at input
      exact congrArg some input
  obtain ⟨first, t, g, hf, before, look, good⟩ := walk.valid owned formed hb hn ins found valid
  refine ⟨fn, i, { tc := R.cells src, pr := R.answers src fn, body, node := i, counted := countedAt body i },
    t, first, g, atLaunch, ?_, look, good⟩
  unfold nodeAt?
  simp only [hb, before, hf, Option.bind_some, id]

/-- The fact at one launch of a run is the code's own. -/
theorem entryCarries (kept : EntryKept w src) : EntryCarries w src start received env m b y k := by
  intro ms p j _ _ st g es cs q L x c a place saved use
  obtain ⟨s, site, _, _, row⟩ := sourceLaunchRow L
  exact kept s g.point g.act es cs q site row _ (List.getElem_mem L.index) x saved c a place use

#print axioms Unbound.valid
#print axioms entryKept
#print axioms entryCarries

end Kernel.MemberEntry
