import Whitefoot.WalkRealizes
import Whitefoot.OpenOrders
import Whitefoot.RaceByEvents
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# What a true walk proves of the realization relation

A walk of one code under the empty environment with every order open, whose
test at each machine includes `envFree`, the record of the trace and
`realizedAt` with states on entry `ins` gives as the analysis does, gives the step clause of `RealizesProgram` under every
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
`nodeAtIns_eq` and `stepRealizes_eq_at` carry the test, which reads the
states from `ins`, to `stepRealizes`.

Nothing here formalizes a sentence of the specification.
-/

namespace Kernel

variable {C P Ty α : Type} [Code C P] [DecidableEq Ty]
variable {c : C} {tc : TypeCells Ty} {prog : Program Ty} {pr : Nat → Nat → Query Ty → Bool}
  {nodeOf : P → Option (Nat × Nat)} {v : Valuation}

/-- Where `ins` gives the analysis's states, `nodeAtIns` is `nodeAt?`. -/
theorem nodeAtIns_eq {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins) (fn j : Nat) :
    nodeAtIns tc prog pr ins fn j = nodeAt? tc prog pr fn j := by
  unfold nodeAtIns nodeAt?
  cases hb : prog[fn]? with
  | none => rfl
  | some b =>
    dsimp only
    rw [hins fn b hb]
    cases ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id <;> cases b.nodes[j]? <;> rfl

/-- `stepRealizes` is `stepRealizesAt` of what `nodeAt?` gives. -/
theorem stepRealizes_eq_at (fn j : Nat) (st : Store) (act : ActId) (before : Nat → Option Store)
    (res : RowResult P) :
    stepRealizes tc v prog nodeOf pr fn j st act before res =
      stepRealizesAt (nodeAt? tc prog pr fn j) v prog nodeOf fn st act before res := by
  unfold stepRealizes stepRealizesAt
  cases nodeAt? tc prog pr fn j with
  | none => rfl
  | some x =>
    obtain ⟨c', st0, node⟩ := x
    cases res <;> rfl

theorem frameRealizedB_spec {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    {m : Machine P} {st : Strand P} {f : Frame P}
    (h : frameRealizedB c tc prog pr nodeOf v ins m st f = true) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc v prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f)
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  unfold frameRealizedB at h
  split at h
  · rename_i fn j hn
    simp only [Bool.and_eq_true] at h
    refine ⟨fn, j, hn, ?_, h.2⟩
    rw [stepRealizes_eq_at, ← nodeAtIns_eq hins]
    exact h.1
  · simp at h

/-- A machine that passes `realizedAt` realizes the node of each of its
running frames. -/
theorem realizedAt_running {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    {env : Env} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (h : realizedAt c tc prog pr nodeOf v ins m = true) (hrun : RunningFrame c env m s st f) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc v prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f)
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := hrun
  have hf : m.strands.find? (·.id == s) = some st := hst
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hf
  unfold realizedAt at h
  rw [hend] at h
  have hall : m.strands.all (strandRealizedB c tc prog pr nodeOf v ins m) = true := by simpa using h
  have hs : strandRealizedB c tc prog pr nodeOf v ins m st = true := List.all_eq_true.mp hall st hmem
  unfold strandRealizedB at hs
  rw [hpend, hmode, hframes] at hs
  exact frameRealizedB_spec hins (f := f) hs

/-- A true walk whose test at each machine includes `envFree`, the record
of the trace and `realizedAt` is true under every environment with every
order open (`walk_unordered_envFree`). -/
theorem walk_every_of_envFree {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x = true)
    (env : Env) : walk c env.unordered node carry leaf n a (Machine.start c) = true := by
  rw [walk_unordered_envFree (env₂ := ({} : Env)) fun x hx => (hnode x hx).1]
  exact hw

/-- A true walk whose test at each machine includes `envFree`, the record of
the trace and `realizedAt` gives the step clause of `RealizesProgram` under
every environment. -/
theorem stepClause_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x = true)
    (env : Env) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (hrun : RunningFrame c env m s st f) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc v prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f)
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  have hx := hnode m (walk_reaches (walk_every_of_envFree hw hnode env) (reaches_unordered hrun.1))
  exact realizedAt_running hins hx.2.2 hrun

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
  simp [hinv] at h3
  exact h3 hmem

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
    (hcap : noReboundHolders tc pr prog = true) {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x = true)
    (env : Env) : RealizesProgram c env tc pr prog nodeOf (fun _ _ => v) := by
  unfold staticPremises at hstatic
  simp only [Bool.and_eq_true] at hstatic
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hstatic
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hentry, h11,
    fun _ _ _ _ hrun => stepClause_of_walk hins hw hnode env hrun, hcreate env, capturesKept_const hcap, hcells⟩

/-- With a test at each end of the walk that the trace has no race by
`racesE`, a derivation that answers nothing and the named constants held at
the start, every machine an execution reaches meets `RunPremises`. -/
theorem runPremises_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hreal : ∀ env, RealizesProgram c env tc pr prog nodeOf (fun _ _ => v))
    {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x = true)
    (hleaf : ∀ b x, leaf b x = true → racesE x.trace.toList = false)
    (hpr : ∀ fn j q, pr fn j q = false)
    (hconst : constantsHeld tc prog (Machine.start c).store = true)
    (env : Env) (m : Machine P) (hr : Reaches c env (Machine.start c) m) :
    RunPremises c env tc pr prog nodeOf (fun _ _ => v) m := by
  have hr' := reaches_unordered hr
  have he := walk_every_of_envFree hw hnode env
  refine ⟨hreal env, ?_, hr, (hnode m (walk_reaches he hr')).2.1, ?_, hconst⟩
  · intro _ _ _ _ fn j _ _ q hq
    rw [hpr fn j q] at hq
    cases hq
  · intro hrace
    obtain ⟨n', hmn, hfn⟩ := walk_ends he hr'
    obtain ⟨u, hu⟩ := reaches_iff_path.mp hr'
    obtain ⟨w, hv⟩ := reaches_iff_path.mp hmn
    have hl := walk_final he (Confluence.Path.append hu hv) hfn
    have hclean := hleaf _ _ hl
    have hn : Race n'.trace := race_of_prefix hrace (prefix_of_reaches hr' hmn)
    have := racesE_of_races hn
    rw [hclean] at this
    cases this

end Kernel
