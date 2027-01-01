module

public import Whitefoot.SourceCopies
public import Whitefoot.DescribeProof.Forms.Closing
public import Whitefoot.DescribeProof.Forms.Writing

/-!
# The construct table's temporaries are unreferred (part L8, #2025)

No reference an execution holds or records selects a place of a temporary
(`machine_plain`), so nothing the trace has refers into one
(`reserved_unreferred`), and neither does a record a row makes
(`row_unreferred`). That is what an assignment's row needs of the temporary in
which it keeps the value it displaces (`spare_of`), and what the end of an edge
asks of the roots the acts do not have.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

/-! ## What a row has done -/

section Prefix

variable {P : Type} {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added acc : List RowEvent}

/-- One instruction leaves a plain row plain, and its store, and records no
reference to a temporary. -/
theorem advance_plain (plain : RowPlain row) (store : StorePlain s) (step : RowAdvance r row s a added next t) :
    RowPlain next ∧ StorePlain t ∧ ∀ e ∈ added, e.toEvKind.Open := by
  have one : ∀ v, ∀ e ∈ [RowEvent.access a v], e.toEvKind.Open := by
    intro v e mem
    rw [List.mem_singleton.1 mem]
    exact True.intro
  cases step with
  | read ha hd hg =>
    cases plain with
    | read _ go => exact ⟨go _ (store.get hg), store, one _⟩
  | consume ha hd hg hp =>
    cases plain with
    | consume _ go => exact ⟨go _ (store.get hg), store.put hp (by intro _ e; cases e), one _⟩
  | write ha hd hp =>
    cases plain with
    | write _ value _ go =>
      exact ⟨go, store.put hp (by intro _ e; cases e; exact value), fun e mem =>
        value.written _ _ _ (List.mem_map.mpr ⟨e, mem, rfl⟩)⟩
  | @claim _ _ _ _ _ old value _ ha hd hg hu hp =>
    cases plain with
    | claim _ gives go =>
      refine ⟨go _ (store.get hg), ?_, one _⟩
      cases value with
      | none =>
        cases hp
        exact store
      | some v => exact store.put hp (by intro _ e; cases e; exact gives _ _ (store.get hg) hu)

/-- So does all a row has done. -/
theorem prefix_plain {start : Row P} {initial : Store} (plain : RowPlain start) (store : StorePlain initial)
    (path : RowPrefix r start initial next t acc) : RowPlain next ∧ StorePlain t ∧ ∀ e ∈ acc, e.toEvKind.Open := by
  induction path with
  | entry => exact ⟨plain, store, fun _ mem => by cases mem⟩
  | step _ move ih =>
    obtain ⟨row, held, old⟩ := ih
    obtain ⟨next, held, new⟩ := advance_plain row held move
    refine ⟨next, held, fun e mem => ?_⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact old e mem
    · exact new e mem

end Prefix

/-! ## Nothing refers into a reserved name -/

section Reserved

variable {act : ActId} {x : String}

theorem open_root {q : Place} (hidden : ¬ OpenName x) (open_ : q.Open) : q.root ≠ .binding act x :=
  fun same => hidden (open_.named _ _ same)

/-- No reference of a plain machine's trace selects a place of a reserved name's
binding. -/
theorem reserved_unreferred {m : Machine SourcePt} (plain : m.Plain) (hidden : ¬ OpenName x) :
    Unreferred m.trace (.binding act x) := by
  intro i e at_ r ts b kind q mem
  have open_ := plain.trace e (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact at_))
  rw [kind] at open_
  exact open_root hidden (open_ q mem)

/-- Nor does a record that binds none. -/
theorem open_apart {acc : List RowEvent} (records : ∀ e ∈ acc, e.toEvKind.Open) (hidden : ¬ OpenName x) :
    RefsApart (.binding act x) acc :=
  fun _ _ _ mem q sel => open_root hidden (records _ mem q sel)

end Reserved

section Machines

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {f : Frame SourcePt}
  {s : StrandId} {strand : Strand SourcePt} {w : Witness R} {permits : HostPermits} {act : ActId} {x : String}
  {t : Store} {events : List RowEvent} {c : Control SourcePt}

/-- A machine an accepted source's execution reaches is plain, where the rows of
the way to it name places of their own frames. -/
theorem machine_plain (h : StaticPremises w permits src env entryStart received)
    (names : ∀ u source, Reaches (R.started src entryStart received) env
      (Machine.start (R.started src entryStart received)) u → stepAt (R.started src entryStart received) env u source = some m →
      RowsStayLocalIn (R.started src entryStart received) env m)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m) :
    m.Plain := by
  have caller : entryStart.CallerPlain := by
    obtain ⟨_, _, typed, _⟩ := h.base.entry.2.typed
    exact typed.callerPlain
  rcases reach.last with rfl | ⟨u, source, before, step⟩
  · exact CopiesUnnamed.start caller
  · exact CopiesUnnamed.plain (c := R.started src entryStart received) caller (SiteCode.rowAt_plain h.contexts.names)
      (names u source before step) ⟨reach, .refl _⟩

/-- Along a race-free execution the context gives locality at the last step. -/
theorem reached_plain (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m) :
    m.Plain :=
  machine_plain h.static (fun u source before step => h.contexts.places u m source before (free u before) step) reach

/-- Neither the trace before a row nor the row's own records refer into a
reserved name's binding. -/
theorem row_unreferred (h : StaticPremises w permits src env entryStart received) (plain : m.Plain)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (hidden : ¬ OpenName x) : Unreferred (m.afterRow s t events).trace (.binding act x) := by
  have records := (SiteCode.rowAt_plain h.contexts.names f.point f.act).checked _ _ _ _ _ plain.store
    (fun _ none_ => by cases none_) row
  rw [afterRow_events]
  exact unreferred_emit (reserved_unreferred plain hidden) (open_apart records.2.2.1 hidden)

/-- The temporary of an assignment's displaced value is no other's. -/
theorem spare_of (h : StaticPremises w permits src env entryStart received) (plain : m.Plain) : Spare R src m f
    strand := by
  have row := SiteCode.rowAt_plain h.contexts.names f.point f.act
  refine ⟨fun p v next t acc path => ?_, reserved_unreferred plain displaced_reserved, fun next t acc path =>
    open_apart (prefix_plain row plain.store path).2.2 displaced_reserved⟩
  obtain ⟨there, _, _⟩ := prefix_plain row plain.store path
  cases there with
  | read _ go =>
    cases go (.owned .unit) (owned_plain _) with
    | write _ _ target _ => exact open_root displaced_reserved (target ⟨⟨_, rfl⟩⟩)

end Machines

end FormsProof

end Kernel
