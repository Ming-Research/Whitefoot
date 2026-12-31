module

public import Whitefoot.Prelude.LinkedLayout
public import Whitefoot.SuppliedConditions
public import Whitefoot.DescribeProof.Forms.Waiting

/-! # A supplied frame cannot be waiting at an atomic statement

Use the begin row in the execution prefix. A pending release, an input
report or a continuation can delay a frame without initiating a guard. -/

@[expose] public section


namespace Kernel.Prelude.LinkedSites

variable {c : LinkedSites} {inv : Inventory} {inputs : Inputs} {apps : List Application}
  {env : Env} {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
  {f : Frame SourcePt} {rest : List (Frame SourcePt)} {base : PointLayout SourcePt}
  {fn : String} {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : SourcePt}

/-- The machine may have a separately supplied entry start. Only the
dispatch at the marked point of the waiting frame matters. -/
private theorem no_begin {C : Type} [Code C SourcePt] {code : C}
    (link : sourceDefinitions inv inputs apps = some c.definitions)
    (reach : Reaches code env (Machine.start code) m)
    (at_ : m.strand? s = some st) (frames : st.frames = f :: rest)
    (mark : (c.layout base).supplied f.point = some fn)
    (dispatch : Code.rowAt code f.point f.act = Code.rowAt c f.point f.act) :
    st.mode ≠ .atomic o h seen next := by
  intro mode
  obtain ⟨prior, run⟩ := ReadyArrivalsProof.execution_of_reaches reach
  obtain ⟨made, _, x, g, callers, store, events, _, _, _, ran, same, _⟩ :=
    FormsProof.waited prior m run st seen at_ mode
  rw [frames] at same
  obtain ⟨rfl, rfl⟩ := List.cons.inj same
  obtain ⟨row, found⟩ := marked_iff.mp mark
  have actual := ran.row
  rw [dispatch, rowAt_supplied found] at actual
  rcases suppliedRow_action link found actual with bad | ⟨_, bad⟩ <;> cases bad

theorem not_waiting (link : sourceDefinitions inv inputs apps = some c.definitions)
    (reach : Reaches c env (Machine.start c) m)
    (at_ : m.strand? s = some st) (frames : st.frames = f :: rest)
    (mark : (c.layout base).supplied f.point = some fn) :
    st.mode ≠ .atomic o h seen next :=
  no_begin link reach at_ frames mark rfl

theorem not_waiting_started {start : EntryStart} (received : start.Formed)
    (link : sourceDefinitions inv inputs apps = some c.definitions)
    (reach : Reaches c env (startWith c start) m)
    (at_ : m.strand? s = some st) (frames : st.frames = f :: rest)
    (mark : (c.layout base).supplied f.point = some fn) :
    st.mode ≠ .atomic o h seen next :=
  no_begin (code := (⟨c, start, received⟩ : Started LinkedSites)) link
    (reaches_started.mpr reach) at_ frames mark rfl

/-- No source membership, successful return, or guard conclusion
is needed to classify the begin row of a reachable wait. -/
theorem guards_defined {start : EntryStart}
    (link : sourceDefinitions inv env.inputs apps = some c.definitions)
    (received : start.Formed) : SuppliedGuardsDefinedFor c (c.layout base) env start := by
  intro m s st f rest fn o header seen next reach at_ frames mark mode
  exact (not_waiting_started received link reach at_ frames mark mode).elim

end Kernel.Prelude.LinkedSites
