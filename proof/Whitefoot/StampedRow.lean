module

public import Whitefoot.Interpreter
public import Whitefoot.RowPrefix

/-! # Events passed from a completed row to its control -/

@[expose] public section


namespace Kernel

variable {P : Type}

theorem WindowStamp.kind_none (waiting : List Root) (raw : Option WindowBoundary) :
    (WindowStamp.mk none waiting raw).kind = RowEvent.toEvKind := by
  funext e
  cases e with
  | refBind => rfl
  | access a v =>
    obtain ⟨kind, place, claim, update, deferred⟩ := a
    cases kind <;> rfl

theorem WindowStamp.kinds_none (waiting : List Root) (raw : Option WindowBoundary) (evs : List RowEvent) :
    (WindowStamp.mk none waiting raw).kinds evs = evs.map RowEvent.toEvKind := by
  simp [WindowStamp.kinds, WindowStamp.kind_none]

theorem rowStamp_overlap {C : Type} [Code C P] (c : C) (m : Machine P) (store : Store)
    (st : Strand P) (f : Frame P) (fs : List (Frame P)) (es : List (P × List (String × Held)))
    (cells : List Cell) (next : P) :
    rowStamp c m store st f fs (.overlap es cells next) = ⟨none, [], none⟩ := rfl

theorem windowStrand_overlap (st : Strand P) (fs : List (Frame P)) (es : List (P × List (String × Held)))
    (cells : List Cell) (next : P) (boundary : Option WindowBoundary) :
    windowStrand st fs (.overlap es cells next) boundary = st := rfl

theorem rowStamp_create {C : Type} [Code C P] (c : C) (m : Machine P) (store : Store)
    (st : Strand P) (f : Frame P) (fs : List (Frame P)) (kind : ObjKind)
    (walk : Owned → List ObjId) (v : Owned) (dest : Place) (next : P) :
    rowStamp c m store st f fs (.create kind walk v dest next) = ⟨none, [], none⟩ := rfl

/-- The controls at which an application's record can be made. -/
def Control.endsWindow : Control P → Bool
  | .ret .. | .scopeExit .. => true
  | _ => false

theorem rowStamp_plain {C : Type} [Code C P] (c : C) (m : Machine P) (store : Store) (st : Strand P)
    (f : Frame P) (fs : List (Frame P)) {ctl : Control P} (plain : ctl.endsWindow = false) :
    rowStamp c m store st f fs ctl = ⟨none, [], none⟩ := by
  cases ctl <;> first | rfl | cases plain

theorem windowStrand_plain (st : Strand P) (fs : List (Frame P)) {ctl : Control P}
    (boundary : Option WindowBoundary) (plain : ctl.endsWindow = false) :
    windowStrand st fs ctl boundary = st := by
  cases ctl <;> first | rfl | cases plain

/-- A strand's only frame has no caller to make a record for. -/
theorem windowBoundary_sole {C : Type} [Code C P] (c : C) (before after : Store) (st : Strand P)
    (f : Frame P) (ctl : Control P) : windowBoundary c before after st f [] ctl = none := by
  cases ctl <;> rfl

theorem rowStamp_sole {C : Type} [Code C P] (c : C) (m : Machine P) (store : Store) (st : Strand P)
    (f : Frame P) (ctl : Control P) : rowStamp c m store st f [] ctl = ⟨none, [], none⟩ := by
  unfold rowStamp
  rw [windowBoundary_sole]
  unfold publishedWindow
  dsimp only
  split <;> rfl

theorem windowStrand_sole (st : Strand P) (ctl : Control P) (boundary : Option WindowBoundary) :
    windowStrand st [] ctl boundary = st := by
  cases ctl <;> rfl

/-- The control receives the row's physical claims and its attributed events.
For a row without a boundary this reduces to the ordinary row machine. -/
def Machine.afterStampedRow (m : Machine P) (s : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) : Machine P :=
  match w.boundary with
  | none => m.afterRow s store evs
  | some _ => (({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims (RowEvent.accesses evs)

theorem Machine.afterStampedRow_eq (m : Machine P) (s : StrandId) (store : Store)
    (evs : List RowEvent) (w : WindowStamp) :
    m.afterStampedRow s store evs w =
      (({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims (RowEvent.accesses evs) := by
  obtain ⟨boundary, waiting, raw⟩ := w
  cases boundary with
  | some => rfl
  | none => rw [WindowStamp.kinds_none]; rfl

/-- A row's control runs at the machine after the stamped row, and its strand
is changed in the window changes alone. -/
theorem Machine.stamped {env : Env} {m : Machine P} {s : StrandId} {store : Store} {evs : List RowEvent}
    {w : WindowStamp} {st : Strand P} {f : Frame P} {fs rest : List (Frame P)} {ctl ctl' : Control P}
    {b : Option WindowBoundary} {accs : List Access} {eff : List Effect} {r : StrandStep P}
    (h : applyControl env ((({ m with store } : Machine P).emit s (w.kinds evs)).noteClaims (RowEvent.accesses evs))
      (windowStrand st rest ctl' b) f fs ctl accs eff = r) :
    ∃ (w : WindowStamp) (windows : List (ActId × List WindowExtent)),
      applyControl env (m.afterStampedRow s store evs w) { st with windows } f fs ctl accs eff = r :=
  ⟨w, (windowStrand st rest ctl' b).windows, by rw [Machine.afterStampedRow_eq]; exact h⟩

end Kernel
