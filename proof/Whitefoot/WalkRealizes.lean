import Whitefoot.WalkSafe
import Whitefoot.Realizes
import Whitefoot.OpenOrders
import Whitefoot.RaceByEvents
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# A walk that shows a code realizes its program

`RealizesProgram` speaks of every step of every running frame of every
machine an execution reaches. For one code whose executions are finite, the
kernel can walk every interleaving (`walk`, `Walk.lean`) and test at each
machine that each running frame's step realizes its node (`realizedAt`). The
test reads the states on entry to the nodes from a list the caller gives
(`nodeAtIns`), which the kernel checks against the analysis once, so that it
does not analyze a body again at each machine. The decidable premises that judge the program alone are gathered in
`staticPremises`, and `noReboundHolders` is what a valuation that is the same
at every machine needs of the analysis to carry the captured symbols
(`CapturesKept`).

A walk of one code under the empty environment with every order open, whose
test at each machine includes `envFree`, the record of the trace and
`realizedAt`, together with the grounds of the oracle's positive
separation answers at those machines, gives the step clause of `RealizesProgram` under every
environment (`realizes_of_tested`): `reaches_unordered` opens the orders of an
execution, under which every machine it reaches is one the walk reaches or
the host's termination of one (`reaches_empty`); a frame runs only where the
execution has not ended, so at a machine the walk reaches (`walk_live_node`),
where `walk_reaches` gives the test. A walk whose test at each machine
includes `statementObjectsLiveB` gives `StatementObjectsLive`
(`statementObjectsLive_of_walk`), since the host's termination keeps the
strands and the objects (`terminate_shape`, `terminate_objects`). With
the program's decidable premises, the creations' walks, lawful cells and
`noReboundHolders` (`capturesKept_const`), it gives `RealizesProgram`
(`realizes_of_walk`). A program that calls the host or takes an input reads
its environment, so its walk is under one environment, takes the host's steps
too, and gives `RealizesProgram` under that one (`realizes_of_walk_under`).
With a test at each end that its trace has no race by
`racesE`, a derivation that answers nothing and the named constants held at
the start, it gives `RunPremises` at every machine an execution reaches
(`runPremises_of_walk`), the race freedom as `firstCaseSafe` has it: the
host's termination keeps the record (`terminate_record`) and adds to the
trace at most its own event, which is no access.
`nodeAtIns_eq` and `stepRealizes_eq_at` carry the test, which reads the
states from the caller's list, to `stepRealizes`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The decidable premises of `RealizesProgram` that judge the program
alone, with `entryTakesNothing`. -/
def staticPremises (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  accepted tc pr prog && programFormed tc pr prog && programArgsApart tc pr prog && callsTyped tc prog &&
    tailArgsFromParams tc pr prog && rowsCover tc pr prog && writesFromRows prog && refArgsApart tc pr prog &&
    namesFormed prog && measuresKept tc pr prog && entryTakesNothing prog

/-- `nodeAt?` with the states on entry to a function's nodes read from
`ins` in place of the analysis: where `ins` gives the analysis's states
(`nodeAtIns_eq`), it is `nodeAt?`, and a walk the kernel follows reads a
literal in place of analyzing a body at each step. -/
def nodeAtIns (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (ins : Nat → Body Ty → List (Option (AState Ty))) (fn j : Nat) : Option (Ctx Ty × AState Ty × Node Ty) :=
  match prog[fn]? with
  | none => none
  | some b =>
    match ((ins fn b)[j]?).bind id, b.nodes[j]? with
    | some st0, some node => some ({ tc, pr := pr fn, body := b, node := j, counted := countedAt b j }, st0, node)
    | _, _ => none

/-- Whether the step of frame `f` of strand `st` realizes the node `nodeOf`
gives its point (`stepRealizes`, with the states on entry read from `ins`)
and, where it joins every strand the frame started, joins none a binding
statement started (`joinsTakeUnboundStarts`), under the valuation `v`. -/
def frameRealizedB (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : P → Option (Nat × Nat)) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) (st : Strand P) (f : Frame P) : Bool :=
  match nodeOf f.point with
  | some (fn, j) =>
    stepRealizesAt (nodeAtIns tc prog pr ins fn j) (nodeAtIns tc prog pr ins) v prog nodeOf fn m.store f.act
        (rowStoreBefore c m st f) st.frames (execRow st.reach (Code.rowAt c f.point f.act) m.store []) &&
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store [])
  | none => false

/-- A finite upper bound for a walk that does not carry creation history.
An instance can give a tighter bound per object. -/
def OwnProgram.creationTypes (prog : OwnProgram Ty) : List Ty :=
  prog.flatMap fun b => b.nodes.filterMap fun node =>
    match node.evs.getLast? with
    | some (.share _ _ t) => some t
    | _ => none

omit [DecidableEq Ty] in
theorem CreatedAs.declared {env : Env} {m : Machine P} {o : ObjId} {t : Ty}
    {c : C} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    (h : CreatedAs c env prog nodeOf m o t) : t ∈ prog.creationTypes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, b, node, _, _, _, _, _, hb, hn, share, _⟩ := h
  exact List.mem_flatMap.mpr ⟨b, List.mem_of_getElem? hb,
    List.mem_filterMap.mpr ⟨node, List.mem_of_getElem? hn, by simp [share]⟩⟩

/-- A walk checks the object record at begin and the contents when a
guard can be evaluated. It needs no contents to begin waiting. -/
def strandStatesB (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (nodeOf : P → Option (Nat × Nat))
    (types : ObjId → List Ty) (m : Machine P) (st : Strand P) : Bool :=
  guardStateFit tc prog nodeOf m st &&
    match beginCapture c m st with
    | none => true
    | some (f, after, o) =>
      m.walks.any (·.1 == o) && (types o).all (beginAtType tc prog nodeOf st.frames f after o)

/-- Realization at running frames and at all guard attempts. -/
def strandRealizedB (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : P → Option (Nat × Nat)) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) (st : Strand P) (types : ObjId → List Ty := fun _ => prog.creationTypes) : Bool :=
  strandStatesB c tc prog nodeOf types m st &&
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ => frameRealizedB c tc prog pr nodeOf v ins m st f
    | _, _, _ => true

/-- Whether every frame of `m` that runs a row (`RunningFrame`) realizes its
node under the valuation `v`, with the states on entry read from `ins`; a
machine whose execution has ended runs none. -/
def realizedAt (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : P → Option (Nat × Nat)) (v : Valuation) (ins : Nat → Body Ty → List (Option (AState Ty)))
    (m : Machine P) (types : ObjId → List Ty := fun _ => prog.creationTypes) : Bool :=
  m.ended.isSome || m.strands.all fun st => strandRealizedB c tc prog pr nodeOf v ins m st types

/-- Whether no reference variable the analysis holds valid on entry to a
node is one the loop whose head the node is may rebind (`reboundAt`): then a
valuation that is the same at every machine carries the captured symbols
(`CapturesCarried`). -/
def noReboundHolders (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) : Bool :=
  (List.range prog.length).all fun fn =>
    match prog[fn]? with
    | some b =>
      (List.range (analyzeBody tc (pr fn) b).pass.ins.length).all fun j =>
        match (analyzeBody tc (pr fn) b).pass.ins[j]? with
        | some (some a) => a.holders.all fun g => g.invalid.isSome || !(reboundAt b j).contains g.name
        | _ => true
    | none => true

/-! ## What a true walk proves -/

variable {α : Type}
variable {c : C} {tc : TypeCells Ty} {prog : OwnProgram Ty} {pr : Nat → Nat → Query Ty → Bool}
  {nodeOf : P → Option (Nat × Nat)} {v : Valuation} {types : ObjId → List Ty}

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
    (frames : List (Frame P)) (res : RowResult P) :
    stepRealizes tc v prog nodeOf pr fn j st act before frames res =
      stepRealizesAt (nodeAt? tc prog pr fn j) (nodeAt? tc prog pr) v prog nodeOf fn st act before frames res := by
  rfl

theorem frameRealizedB_spec {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    {m : Machine P} {st : Strand P} {f : Frame P}
    (h : frameRealizedB c tc prog pr nodeOf v ins m st f = true) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc v prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f) st.frames
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  unfold frameRealizedB at h
  split at h
  · rename_i fn j hn
    simp only [Bool.and_eq_true] at h
    refine ⟨fn, j, hn, ?_, h.2⟩
    have hnodes : nodeAtIns tc prog pr ins = nodeAt? tc prog pr :=
      funext fun fn => funext (nodeAtIns_eq hins fn)
    rw [stepRealizes_eq_at, ← hnodes]
    exact h.1
  · simp at h

/-- A machine that passes `realizedAt` realizes the node of each of its
running frames. -/
theorem realizedAt_running {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    {env : Env} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (h : realizedAt c tc prog pr nodeOf v ins m types = true) (hrun : RunningFrame c env m s st f) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc v prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f) st.frames
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := hrun
  have hf : m.strands.find? (·.id == s) = some st := hst
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hf
  unfold realizedAt at h
  rw [hend] at h
  have hall := (Bool.or_eq_true_iff.mp h).resolve_left (by decide)
  have hs := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall st hmem)).2
  rw [hpend, hmode, hframes] at hs
  exact frameRealizedB_spec hins (f := f) hs

/-- The host's termination keeps whether the machine records its trace. -/
theorem terminate_record {env : Env} {x m : Machine P} (h : stepAt c env x .terminate = some m) :
    m.record = x.record := by
  simp only [stepAt] at h
  split at h
  · unfold terminateStep at h
    split at h
    · split at h
      · cases h
        rfl
      · cases h
    · cases h
  · cases h

/-- The host's termination keeps the machine's objects. -/
theorem terminate_objects {env : Env} {x m : Machine P} (h : stepAt c env x .terminate = some m) :
    m.objects = x.objects := by
  simp only [stepAt] at h
  split at h
  · unfold terminateStep at h
    split at h
    · split at h
      · cases h
        rfl
      · cases h
    · cases h
  · cases h

/-- A true walk under the empty environment with every order open, whose
test at each machine includes `envFree` and `statementObjectsLiveB`, gives
`StatementObjectsLive` under every environment: every machine an execution
reaches is one the walk reaches or the host's termination of one
(`reaches_empty`), which keeps the strands and the objects. -/
theorem statementObjectsLive_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hfree : ∀ x, node x = true → envFree c x = true)
    (hlive : ∀ x, node x = true → statementObjectsLiveB x = true) (env : Env) :
    StatementObjectsLive c env := by
  intro m hr
  rcases reaches_empty hw hfree (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
  · exact (statementObjectsLiveB_iff m).mp (hlive m (walk_reaches hw hm))
  · have hxl := (statementObjectsLiveB_iff x).mp (hlive x (walk_reaches hw hx))
    have hobj : ∀ o, m.obj? o = x.obj? o := fun o => by
      unfold Machine.obj?
      rw [terminate_objects ht]
    intro st hst o ho
    rw [(terminate_shape ht).2.2.1] at hst
    rw [hobj o]
    exact hxl st hst o ho

/-- Under every environment with every order open, a machine an execution
reaches whose execution has not ended is one a true walk under the empty
environment reaches, where its test at each machine includes `envFree`
(`reaches_empty`): the host's termination of a machine ends the execution. -/
theorem walk_live_node {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hfree : ∀ x, node x = true → envFree c x = true) {env : Env} {m : Machine P}
    (hr : Reaches c env.unordered (Machine.start c) m) (hend : m.ended = none) : node m = true := by
  rcases reaches_empty hw hfree hr with hm | ⟨_, _, ht⟩
  · exact walk_reaches hw hm
  · have he := (terminate_shape ht).1
    rw [hend] at he
    cases he

/-- A walk whose test at each machine includes `envFree` meets no step the
environment gives a value, so `HostValuesFit` holds under every
environment. -/
theorem hostValuesFit_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hfree : ∀ x, node x = true → envFree c x = true) (env : Env) (val : Machine P → Frame P → Valuation) :
    HostValuesFit c env tc pr prog nodeOf val := by
  intro m s st f store evs ctl fn j b node' run live res _ _ _
  have quiet := readsEnv_free (hfree m (walk_live_node hw hfree (reaches_unordered run.1) run.2.1)) s
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := run
  have no : ctl.readsEnv = false := by
    simpa [readsEnv, hend, hst, live, hmode, hpend, rowReadsEnv, hframes, res] using quiet
  cases ctl <;> first | rfl | simp [Control.readsEnv] at no

/-- A general oracle need not enumerate its answers. For each machine
passing the walk's test, supply the covering comparisons of the positive
answers at its running frames. An empty oracle has none to supply. -/
def answersGroundedAt (c : C) (tc : TypeCells Ty) (prog : OwnProgram Ty) (pr : Nat → Nat → Query Ty → Bool)
    (nodeOf : P → Option (Nat × Nat)) (v : Valuation) (m : Machine P) : Prop :=
  ∀ env s st f, RunningFrame c env m s st f → ∀ fn j, nodeOf f.point = some (fn, j) →
    ∀ p q, pr fn j (.apart p q) = true → ∃ b, prog[fn]? = some b ∧
      apartGround tc (pr fn j) b v m.store f.act p q = true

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
      ∀ store act rt, CapturesCarried tc (reboundAt b j) a v v store act ∧
        HeaderLayouts tc (reboundAt b j) a v store rt act := by
    intro fn j b a hb ha store act rt
    constructor
    · intro g hg hinv
      exact ⟨fun hr _ => absurd hr (not_rebound_of_noReboundHolders h hb ha hg hinv),
        fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
    · intro g hg hinv hr
      exact absurd hr (not_rebound_of_noReboundHolders h hb ha hg hinv)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨fun _ _ fn j b a _ hb ha => key fn j b a hb ha _ _ _,
    fun _ _ _ _ _ _ fn j b a _ hb ha => key fn j b a hb ha _ _ _,
    fun _ _ _ _ _ _ _ _ => rfl⟩

/-- Whether the values environment `env` gives the row of `st`'s running frame
are of their declared types' shapes (`controlValuesFit`). -/
def strandValuesFit (c : C) (env : Env) (tc : TypeCells Ty) (prog : OwnProgram Ty)
    (pr : Nat → Nat → Query Ty → Bool) (nodeOf : P → Option (Nat × Nat)) (v : Valuation) (m : Machine P)
    (st : Strand P) : Bool :=
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ =>
    match nodeOf f.point, execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | some (fn, j), .ok store _ ctl =>
      match prog[fn]? with
      | some b =>
        match b.nodes[j]? with
        | some node =>
          controlValuesFit env { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } v prog node store
            m f ctl
        | none => true
      | none => true
    | _, _ => true
  | _, _, _ => true

/-- `strandValuesFit` at every strand of each machine an execution reaches
before its end gives `HostValuesFit` under that environment. -/
theorem hostValuesFit_of_tested {env : Env}
    (tested : ∀ m : Machine P, Reaches c env (Machine.start c) m → m.ended = none →
      (m.strands.all (strandValuesFit c env tc prog pr nodeOf v m)) = true) :
    HostValuesFit c env tc pr prog nodeOf (fun _ _ => v) := by
  intro m s st f store evs ctl fn j b node run _ res hp hb hn
  obtain ⟨reach, hend, hst, hpend, hmode, rest, hframes⟩ := run
  have found : m.strands.find? (·.id == s) = some st := hst
  have fits := List.all_eq_true.mp (tested m reach hend) st (List.mem_of_find?_eq_some found)
  unfold strandValuesFit at fits
  rw [hpend, hmode, hframes] at fits
  dsimp only at fits
  rw [hp, res] at fits
  dsimp only at fits
  rw [hb] at fits
  dsimp only at fits
  rw [hn] at fits
  exact fits

/-- A code realizes its program under an environment where its program
meets the decidable premises, its entry is node 0 of function 0, its
creations carry their types' walks, its cells are lawful, no valid reference
variable is one a loop may rebind, every machine an execution reaches before
its end passes `realizedAt` with grounded separation answers, the objects its
strands' atomic statements hold or have begun on live, and the values the
environment gives fit. -/
theorem realizes_of_tested {env : Env}
    (hstatic : staticPremises tc pr prog = true) (hentry : nodeOf (Code.entry c) = some (0, 0))
    (hcreate : CreationsWalkTheirType c env tc prog nodeOf) (hcells : LawfulCells tc)
    (hcover : ∀ m o t, CreatedAs c env prog nodeOf m o t → t ∈ types o)
    (hcap : noReboundHolders tc pr prog = true) {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (tested : ∀ m : Machine P, Reaches c env (Machine.start c) m → m.ended = none →
      realizedAt c tc prog pr nodeOf v ins m types = true)
    (hground : ∀ m : Machine P, Reaches c env (Machine.start c) m → m.ended = none →
      answersGroundedAt c tc prog pr nodeOf v m)
    (hvalues : HostValuesFit c env tc pr prog nodeOf (fun _ _ => v)) (hlive : StatementObjectsLive c env) :
    RealizesProgram c env tc pr prog nodeOf (fun _ _ => v) := by
  unfold staticPremises at hstatic
  simp only [Bool.and_eq_true] at hstatic
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hstatic
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hentry, h11, ?_, ⟨⟨hcreate, hvalues⟩, ?_⟩,
    ⟨capturesKept_const hcap, hlive⟩, hcells⟩
  · intro m s st f hrun
    obtain ⟨fn, j, hp, hstep, hjoin⟩ := realizedAt_running hins (tested m hrun.1 hrun.2.1) hrun
    exact ⟨fn, j, hp, hstep, hjoin, hground m hrun.1 hrun.2.1 env s st f hrun fn j hp⟩
  intro m reach live st mem
  have checked := tested m reach live
  unfold realizedAt at checked
  rw [live] at checked
  have hall := (Bool.or_eq_true_iff.mp checked).resolve_left (by decide)
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall st mem)).1
  have state := Bool.and_eq_true_iff.mp ok
  refine ⟨state.1, ?_⟩
  intro f after o beginAt
  have capture := state.2
  rw [beginAt] at capture
  exact ⟨(Bool.and_eq_true_iff.mp capture).1, fun t ht =>
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp capture).2 t (hcover m o t ht)⟩

/-- A code realizes its program under every environment where a walk of every
interleaving, none of whose steps reads the environment, tests what
`realizes_of_tested` asks of each machine. -/
theorem realizes_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hstatic : staticPremises tc pr prog = true) (hentry : nodeOf (Code.entry c) = some (0, 0))
    (hcreate : ∀ env, CreationsWalkTheirType c env tc prog nodeOf) (hcells : LawfulCells tc)
    (hcover : ∀ env m o t, CreatedAs c env prog nodeOf m o t → t ∈ types o)
    (hcap : noReboundHolders tc pr prog = true) {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x types = true)
    (hlive : ∀ x, node x = true → statementObjectsLiveB x = true)
    (hground : ∀ x, node x = true → answersGroundedAt c tc prog pr nodeOf v x)
    (env : Env) : RealizesProgram c env tc pr prog nodeOf (fun _ _ => v) :=
  have at_ : ∀ m : Machine P, Reaches c env (Machine.start c) m → m.ended = none → node m = true :=
    fun _ reach live => walk_live_node hw (fun x h => (hnode x h).1) (reaches_unordered reach) live
  realizes_of_tested hstatic hentry (hcreate env) hcells (hcover env) hcap hins
    (fun m reach live => (hnode m (at_ m reach live)).2.2) (fun m reach live => hground m (at_ m reach live))
    (hostValuesFit_of_walk hw (fun x h => (hnode x h).1) env _)
    (statementObjectsLive_of_walk hw (fun x h => (hnode x h).1) hlive env)

/-- The same of one environment, whose steps the walk takes itself, the
host's production of an outcome among them: the steps may read the
environment, and the walk tests that what they read fits
(`strandValuesFit`). -/
theorem realizes_of_walk_under {env : Env} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hstatic : staticPremises tc pr prog = true) (hentry : nodeOf (Code.entry c) = some (0, 0))
    (hcreate : CreationsWalkTheirType c env tc prog nodeOf) (hcells : LawfulCells tc)
    (hcover : ∀ m o t, CreatedAs c env prog nodeOf m o t → t ∈ types o)
    (hcap : noReboundHolders tc pr prog = true) {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hins : ∀ fn b, prog[fn]? = some b → ins fn b = (analyzeBody tc (pr fn) b).pass.ins)
    (hw : walk c env node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true → realizedAt c tc prog pr nodeOf v ins x types = true ∧
      (x.strands.all (strandValuesFit c env tc prog pr nodeOf v x)) = true ∧ statementObjectsLiveB x = true)
    (hground : ∀ x, node x = true → answersGroundedAt c tc prog pr nodeOf v x) :
    RealizesProgram c env tc pr prog nodeOf (fun _ _ => v) :=
  realizes_of_tested hstatic hentry hcreate hcells hcover hcap hins
    (fun m reach _ => (hnode m (walk_reaches hw reach)).1) (fun m reach _ => hground m (walk_reaches hw reach))
    (hostValuesFit_of_tested fun m reach _ => (hnode m (walk_reaches hw reach)).2.1)
    fun m reach => (statementObjectsLiveB_iff m).mp (hnode m (walk_reaches hw reach)).2.2

/-- With a test at each end of the walk that the trace has no race by
`racesE`, a derivation that answers nothing and the named constants held at
the start, every machine an execution reaches meets `RunPremises`. -/
theorem runPremises_of_walk {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hreal : ∀ env, RealizesProgram c env tc pr prog nodeOf (fun _ _ => v))
    {ins : Nat → Body Ty → List (Option (AState Ty))}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true →
      envFree c x = true ∧ x.record = true ∧ realizedAt c tc prog pr nodeOf v ins x types = true)
    (hleaf : ∀ b x, leaf b x = true → racesE x.trace.toList = false)
    (hpr : ∀ fn j q, pr fn j q = false)
    (hconst : constantsHeld tc prog (Machine.start c).store = true)
    (env : Env) (m : Machine P) (hr : Reaches c env (Machine.start c) m) :
    RunPremises c env tc pr prog nodeOf (fun _ _ => v) m := by
  have hfree : ∀ x, node x = true → envFree c x = true := fun x h => (hnode x h).1
  -- A machine the walk reaches has no race: an end the walk reaches from it
  -- has none, and its trace extends the machine's.
  have walked : ∀ x, Reaches c ({} : Env).unordered (Machine.start c) x → ¬ Race x.trace := by
    intro x hx hrace
    obtain ⟨n', hxn, hfn⟩ := walk_ends hw hx
    obtain ⟨u, hu⟩ := reaches_iff_path.mp hx
    obtain ⟨w, hv⟩ := reaches_iff_path.mp hxn
    have hl := walk_final hw (Confluence.Path.append hu hv) hfn
    have hclean := hleaf _ _ hl
    have hn : Race n'.trace := race_of_prefix hrace (prefix_of_reaches hx hxn)
    have := racesE_of_races hn
    rw [hclean] at this
    cases this
  refine ⟨hreal env, ?_, hr, ?_, ?_, hconst⟩
  · intro _ _ _ _ fn j _ _ _ _ q hq
    rw [hpr fn j q] at hq
    cases hq
  · rcases reaches_empty hw hfree (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
    · exact (hnode m (walk_reaches hw hm)).2.1
    · rw [terminate_record ht]
      exact (hnode x (walk_reaches hw hx)).2.1
  · intro hrace
    rcases reaches_empty hw hfree (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
    · exact walked m hm hrace
    · obtain ⟨_, _, _, _, _, hv⟩ := terminate_shape ht
      rcases hv with hv | hv
      · rw [hv] at hrace
        exact walked x hx (race_of_push hrace fun _ h => by cases h)
      · rw [hv] at hrace
        exact walked x hx hrace

end Kernel
