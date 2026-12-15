import Whitefoot.WalkRealizes
import Whitefoot.OpenOrders
import Whitefoot.RaceByEvents
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# What a true walk proves of the realization relation

A walk of one code under the empty environment with every order open, whose
test at each machine includes `checked`, the record of the trace and
`realizedAt`, gives the step clause of `RealizesProgram` under every
environment (`stepClause_of_walk`): `reaches_unordered` opens the orders of
an execution, `walk_unordered_envFree` carries the walk to every environment
with every order open, and `walk_reaches` gives the test at the machine. With
the program's decidable premises, the creations' walks, lawful cells and
`noReboundHolders`, which a valuation that is the same at every machine needs
(`capturesKept_const`), it gives `RealizesProgram` (`realizes_of_walk`); with
a test at each end that its trace has no race by `racesE`, a derivation that
answers nothing and the named constants held at the start, it gives
`RunPremises` at every machine an execution reaches (`runPremises_of_walk`),
the race freedom as `firstCaseSafe` has it.

Nothing here formalizes a sentence of the specification.
-/

namespace Kernel

variable {C P Ty α : Type} [Code C P] [DecidableEq Ty]
variable {c : C} {tc : TypeCells Ty} {prog : Program Ty} {pr : Nat → Nat → Query Ty → Bool}
  {nodeOf : P → Option (Nat × Nat)} {v : Valuation}

theorem frameRealizedB_spec {m : Machine P} {st : Strand P} {f : Frame P}
    (h : frameRealizedB c tc prog pr nodeOf v m st f = true) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc v prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f)
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  unfold frameRealizedB at h
  split at h
  · rename_i fn j hn
    simp only [Bool.and_eq_true] at h
    exact ⟨fn, j, hn, h.1, h.2⟩
  · simp at h

/-- A machine that passes `realizedAt` realizes the node of each of its
running frames. -/
theorem realizedAt_running {env : Env} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (h : realizedAt c tc prog pr nodeOf v m = true) (hrun : RunningFrame c env m s st f) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc v prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f)
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := hrun
  have hf : m.strands.find? (·.id == s) = some st := hst
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hf
  unfold realizedAt at h
  rw [hend] at h
  have hall : m.strands.all (strandRealizedB c tc prog pr nodeOf v m) = true := by simpa using h
  have hs : strandRealizedB c tc prog pr nodeOf v m st = true := List.all_eq_true.mp hall st hmem
  unfold strandRealizedB at hs
  rw [hpend, hmode, hframes] at hs
  exact frameRealizedB_spec (f := f) hs

/-- A true walk whose test at each machine includes `checked`, the record of
the trace and `realizedAt` gives the step clause of `RealizesProgram` under
every environment. -/
theorem stepClause_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      checked c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v x = true)
    (env : Env) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (hrun : RunningFrame c env m s st f) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc v prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f)
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  have he : walk c env.unordered node carry leaf n a (Machine.start c) = true := by
    rw [walk_unordered_envFree (env₂ := ({} : Env)) fun x hx => (checked_parts x (hnode x hx).1).1]
    exact hw
  have hx := hnode m (walk_reaches he (reaches_unordered hrun.1))
  exact realizedAt_running hx.2.2 hrun

/-- What `noReboundHolders` gives at one node: a reference variable the
analysis holds valid on entry to it is not one its loop may rebind. -/
theorem not_rebound_of_noReboundHolders (h : noReboundHolders tc pr prog = true) {fn j : Nat}
    {b : Body Ty} {a : AState Ty} (hb : prog[fn]? = some b)
    (ha : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a)) {g : Holder Ty}
    (hg : g ∈ a.holders) (hinv : g.invalid = none) : g.name ∉ reboundAt b j := by
  have hfn : fn < prog.length := (List.getElem?_eq_some_iff.mp hb).1
  have hj : j < (analyzeBody tc (pr fn) b).pass.ins.length := (List.getElem?_eq_some_iff.mp ha).1
  unfold noReboundHolders at h
  have h1 := List.all_eq_true.mp h fn (List.mem_range.mpr hfn)
  simp only [hb] at h1
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simp only [ha] at h2
  have h3 : (g.invalid.isSome || !(reboundAt b j).contains g.name) = true := List.all_eq_true.mp h2 g hg
  intro hmem
  have hc : (reboundAt b j).contains g.name = true := by simpa using hmem
  simp [hinv, hc] at h3

/-- A valuation that is the same at every machine carries the captured
symbols wherever no valid reference variable is one a loop may rebind. -/
theorem capturesKept_const {env : Env} (h : noReboundHolders tc pr prog = true) :
    CapturesKept c env tc pr prog nodeOf (fun _ _ => v) := by
  have key : ∀ fn j b a, prog[fn]? = some b → (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some a) →
      ∀ store act, CapturesCarried tc (reboundAt b j) a v v store act := by
    intro fn j b a hb ha store act g hg hinv
    exact ⟨fun hr _ => absurd hr (not_rebound_of_noReboundHolders h hb ha hg hinv),
      fun _ _ _ _ _ => rfl⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨fun _ _ fn j b a _ hb ha => key fn j b a hb ha _ _,
    fun _ _ _ _ _ _ fn j b a _ hb ha => key fn j b a hb ha _ _,
    fun _ _ _ _ _ _ _ _ => rfl⟩

/-- A code realizes its program under every environment where its program
meets the decidable premises, its entry is node 0 of function 0, its
creations carry their types' walks, its cells are lawful, no valid reference
variable is one a loop may rebind, and a walk of every interleaving tests
that every running frame realizes its node. -/
theorem realizes_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hstatic : staticPremises tc pr prog = true) (hentry : nodeOf (Code.entry c) = some (0, 0))
    (hcreate : ∀ env, CreationsWalkTheirType c env tc prog nodeOf) (hcells : LawfulCells tc)
    (hcap : noReboundHolders tc pr prog = true)
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      checked c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v x = true)
    (env : Env) : RealizesProgram c env tc pr prog nodeOf (fun _ _ => v) := by
  unfold staticPremises at hstatic
  simp only [Bool.and_eq_true] at hstatic
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hstatic
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hentry, h11,
    fun _ _ _ _ hrun => stepClause_of_walk hw hnode env hrun, hcreate env, capturesKept_const hcap, hcells⟩

/-- With a test at each end of the walk that the trace has no race by
`racesE`, a derivation that answers nothing and the named constants held at
the start, every machine an execution reaches meets `RunPremises`. -/
theorem runPremises_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hreal : ∀ env, RealizesProgram c env tc pr prog nodeOf (fun _ _ => v))
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      checked c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v x = true)
    (hleaf : ∀ b x, leaf b x = true → racesE x.trace.toList = false)
    (hpr : ∀ fn j q, pr fn j q = false)
    (hconst : constantsHeld tc prog (Machine.start c).store = true)
    (env : Env) (m : Machine P) (hr : Reaches c env (Machine.start c) m) :
    RunPremises c env tc pr prog nodeOf (fun _ _ => v) m := by
  have hr' := reaches_unordered hr
  obtain ⟨_, hleafAll, hends⟩ := walk_safe hw (fun x hx => checked_parts x (hnode x hx).1) env
  have he : walk c env.unordered node carry leaf n a (Machine.start c) = true := by
    rw [walk_unordered_envFree (env₂ := ({} : Env)) fun x hx => (checked_parts x (hnode x hx).1).1]
    exact hw
  refine ⟨hreal env, ?_, hr, (hnode m (walk_reaches he hr')).2.1, ?_, hconst⟩
  · intro _ _ _ _ fn j _ _ q hq
    rw [hpr fn j q] at hq
    cases hq
  · intro hrace
    obtain ⟨n', hmn, hfn⟩ := hends m hr'
    obtain ⟨u, hu⟩ := reaches_iff_path.mp hr'
    obtain ⟨w, hv⟩ := reaches_iff_path.mp hmn
    have hl := hleafAll (u ++ w) n' (Confluence.Path.append hu hv) hfn
    have hclean := hleaf _ _ hl
    have hn : Race n'.trace := race_of_prefix hrace (prefix_of_reaches hr' hmn)
    have := racesE_of_races hn
    rw [hclean] at this
    cases this

end Kernel
