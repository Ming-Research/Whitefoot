module

public import Whitefoot.OwnProofs.AttemptsRealized
public import Whitefoot.SafetyProof.LaunchPositions
public import Whitefoot.SafetyProof.Contexts
public import Whitefoot.SourceHandles

@[expose] public section


namespace Kernel.MemberEntry

variable {Ty : Type} [DecidableEq Ty]

/-- Count only records consumed by matchRefRecords. Accesses and
interleaved atomic bindings do not move the capture cursor. -/
def captureSlot (act : ActId) : List (RefCapture Ty) → List RowEvent → Nat → Nat
  | b :: bs, .refBind r _ _ :: rows, n+1 =>
    if r == .binding act b.name then captureSlot act bs rows n + 1
    else captureSlot act (b :: bs) rows n
  | bs, .access .. :: rows, n+1 => captureSlot act bs rows n
  | _, _, _ => 0

omit [DecidableEq Ty] in
theorem prefixMatchAt {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {bs : List (RefCapture Ty)}
    {rows : List RowEvent} {b : RefCapture Ty} {ts : List Place} {base : RefSupport} {n : Nat}
    (matched : recordsFollow tc val st act bs rows = true)
    (record : rows[n]? = some (.refBind (.binding act b.name) ts base))
    (atSlot : bs[captureSlot act bs rows n]? = some b) :
    b.matchesRecord tc val st act ts base = true := by
  induction rows generalizing bs n with
  | nil => simp at record
  | cons row rows ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at record
      subst row
      cases bs with
      | nil => simp at atSlot
      | cons head tail =>
        simp only [captureSlot, List.getElem?_cons_zero, Option.some.injEq] at atSlot
        subst head
        simp [recordsFollow] at matched
        exact matched.1
    | succ n =>
      rw [List.getElem?_cons_succ] at record
      cases row with
      | access a v =>
        rw [captureSlot] at atSlot
        exact ih (by simpa only [recordsFollow] using matched) record atSlot
      | refBind root targets q =>
        cases bs with
        | nil => simp at atSlot
        | cons head tail =>
          rw [captureSlot] at atSlot
          rw [recordsFollow] at matched
          split at matched
          · rename_i equal
            rw [ite_eq_left equal, List.getElem?_cons_succ] at atSlot
            exact ih (Bool.and_eq_true_iff.mp matched).2 record atSlot
          · rename_i different
            rw [ite_eq_right different] at atSlot
            exact ih matched record atSlot

theorem attemptedCapture {P : Type} {c : Ctx Ty} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {r : StrandReach} {frames : List (Frame P)} {val : Valuation} {entry : Store} {act : ActId}
    {before : Nat → Option Store} {a : AState Ty} {node : Node Ty}
    {row : Row P} {now : Store} {acc : List RowEvent}
    {b : RefCapture Ty} {ts : List Place} {base : RefSupport} {n : Nat}
    (attempt : attemptRealizes c prog nodeOf r frames val entry act before a node row now acc = true)
    (record : acc[n]? = some (.refBind (.binding act b.name) ts base))
    (atSlot : let bs := nodeCaptures c val act before a node.evs
              bs[captureSlot act bs acc n]? = some b) :
    b.matchesRecord c.tc val entry act ts base = true := by
  simp only [attemptRealizes, Bool.and_eq_true] at attempt
  exact prefixMatchAt attempt.1.1.1 record atSlot

omit [DecidableEq Ty] in
theorem matchAt {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {begun : Root → List Place → RefSupport → Bool} {bs : List (RefCapture Ty)}
    {rows : List RowEvent} {b : RefCapture Ty} {ts : List Place} {base : RefSupport} {n : Nat}
    (matched : matchRefRecords tc val st act begun bs rows = true)
    (record : rows[n]? = some (.refBind (.binding act b.name) ts base))
    (atSlot : bs[captureSlot act bs rows n]? = some b) :
    b.matchesRecord tc val st act ts base = true := by
  have followed := AttemptsRealized.recordsFollow_of (transfer := begun) [] rows bs
    (by simpa using matched : matchRefRecords tc val st act begun bs (rows ++ []) = true)
  exact prefixMatchAt followed record atSlot

#print axioms attemptedCapture

/-- The actual row and its ownership node at a numbered step. -/
def CheckedRow {R : Reader} (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (n : Nat) (st : Strand SourcePt)
    (fr : Frame SourcePt) (c : Ctx R.BodyTy) (input : AState R.BodyTy) (evs : List (Ev R.BodyTy)) : Prop :=
  (ms n).strand? st.id = some st ∧ (∃ fs, st.frames = fr :: fs) ∧
  stepBy code env (ms n) st.id = some (ms (n+1)) ∧
  ∃ f j body node, w.nodeOf fr.point = some (f,j) ∧ (R.bodies src)[f]? = some body ∧
    body.nodes[j]? = some node ∧ node.evs = evs ∧ c = ctxAt (R.cells src) (R.answers src f) body j ∧
    ((analyzeBody (R.cells src) (R.answers src f) body).pass.ins[j]?).bind id = some input

/-- A binding of a source event, identified both in the physical row and
in the ordered captures. A launch argument has no such forming event. -/
def Formation {R : Reader} (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (root : Root) (v : Held)
    (ts : List Place) (i : Nat) (h : Holder R.BodyTy) (a : AState R.BodyTy) : Prop :=
  ∃ n st fr c input evs, n < j ∧ CheckedRow w src code env ms n st fr c input evs ∧
    ∃ store rows ctl, execRow st.reach (Code.rowAt code fr.point fr.act) (ms n).store [] =
      .ok store rows ctl ∧
    (ms n).trace.size ≤ i ∧ i < (ms (n+1)).trace.size ∧
    rows[i - (ms n).trace.size]? = some (.refBind root ts v.support) ∧
    ∃ e, (ms (n+1)).trace[i]? = some e ∧ e.strand = st.id ∧ e.kind = .refBind root ts v.support ∧
    let val := w.ownVal (ms n) fr
    let before := Row.storeBefore st.reach fr.point (Code.rowAt code fr.point fr.act) (ms n).store
    let bs := nodeCaptures c val fr.act before input evs
    let slot := captureSlot fr.act bs rows (i - (ms n).trace.size)
    matchRefRecords c.tc val (ms n).store fr.act (atomicBindMatches fr.act evs) bs rows = true ∧
    ∃ left ev right d b, evs = left ++ ev :: right ∧
      slot = (nodeCaptures c val fr.act before input left).length + d ∧
      ev.boundRefs[d]? = some h.name ∧
      a = (evStep c (capturesThrough c val fr.act before input left).input ev).1 ∧
      a.holders.find? (·.name == h.name) = some h ∧
      bs[slot]? = some b ∧ b.name = h.name ∧ b.targets = h.targets ∧
      root = .binding fr.act h.name

/-- A binding the begin of an atomic statement made [SHARE-2]: the row's record
names a binding of the statement and selects an object's whole state. The source
writes no formation for it. -/
def Opening {R : Reader} (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (root : Root) (v : Held)
    (ts : List Place) (i : Nat) (h : Holder R.BodyTy) (a : AState R.BodyTy) : Prop :=
  ∃ n st fr c input evs, n < j ∧ CheckedRow w src code env ms n st fr c input evs ∧
    ∃ store rows ctl, execRow st.reach (Code.rowAt code fr.point fr.act) (ms n).store [] =
      .ok store rows ctl ∧
    (ms n).trace.size ≤ i ∧ i < (ms (n+1)).trace.size ∧
    rows[i - (ms n).trace.size]? = some (.refBind root ts v.support) ∧
    (∃ e, (ms (n+1)).trace[i]? = some e ∧ e.strand = st.id ∧ e.kind = .refBind root ts v.support) ∧
    atomicBindMatches fr.act evs root ts v.support = true ∧ root = .binding fr.act h.name ∧
    a = evs.foldl (fun s e => (evStep c s e).1) input ∧ a.holders.find? (·.name == h.name) = some h

/-- The exact tests performed by the window fold must occur in this
transfer, including when the selected range has no elements. -/
def WindowTransfer (c : Ctx Ty) (a b : AState Ty) (tests : List (InvEv (Loc Ty) String))
    (h : Holder Ty) (x : RPlace Ty) (w : Ty) (change : WindowChange) (xl : Loc Ty) : Prop :=
  xl ∈ resolve a x ∧ (∃ l ∈ h.targets, intoWindow c w xl l = true) ∧
  ∃ rest, tests = (resolve a x).map (fun q => InvEv.other fun t =>
    intoWindow c w q t && !callKeeps c a change q t) ++ rest ∧
    RowEditEvents.Steps c (endWindowRefs c a x w (callKeeps c a change)) b rest

theorem WindowTransfer.noDirect {c : Ctx Ty} {a b : AState Ty} {h : Holder Ty}
    {x : RPlace Ty} {w : Ty} {xl : Loc Ty} {tests}
    (transfer : WindowTransfer c a b tests h x w .removes xl)
    (direct : c.body.rowCalls.contains c.node = true)
    (ok : h.invalid = none) (mem : h ∈ b.holders) : False := by
  obtain ⟨resolved, ⟨l, target, inside⟩, _, _, rest⟩ := transfer
  exact directRemoval c a x w xl l h direct resolved inside target ok (rest.survive ok mem).1

theorem WindowTransfer.nonempty {c : Ctx Ty} {a b : AState Ty} {h : Holder Ty}
    {x : RPlace Ty} {w : Ty} {xl : Loc Ty} {change tests}
    (transfer : WindowTransfer c a b tests h x w change xl) : tests ≠ [] := by
  obtain ⟨resolved, _, rest, rfl, _⟩ := transfer
  intro empty
  have nil := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp empty).1
  rw [nil] at resolved
  contradiction

/-- The source operation and its input within a node. This part of the
correspondence can be checked before the row finishes. -/
def WindowIn (c : Ctx Ty) (input : AState Ty) (evs : List (Ev Ty))
    (ts : List Place) (support : RefSupport) (a : AState Ty) (x : RPlace Ty)
    (ty : Ty) (change : WindowChange) (xl : Loc Ty) (val : Valuation) (s : Store) (act : ActId) : Prop :=
    ∃ left ev right f args writes prior rest, evs = left ++ ev :: right ∧
      ((∃ dests tail, ev = .call f args writes dests tail) ∨ (∃ p, ev = .update p f args writes)) ∧
      windowChanges c writes = prior ++ (x,ty,change)::rest ∧
      let entry := left.foldl (fun state op => (evStep c state op).1) input
      let afterArgs := (RowEditEvents.argsFrom c args entry []).1
      a = prior.foldl (RowEditEvents.windowStepFn c) (writes.foldl (writeEffect c) afterArgs) ∧
      xl ∈ resolve a x ∧ ∃ q, locHolds c.tc val s act xl [q] none = true ∧
        ((∃ base, support.base = some base ∧ base.toPlace = q) ∨
          ∃ p ∈ ts, intoWindowAt q p = true)

/-- Anchor a substituted call to its first emitted event, independently
of whether any access writes the entire window. The index of the change
fixes the input of its own fold step. -/
def WindowAt {R : Reader} (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (ts : List Place) (support : RefSupport)
    (idx : Nat) (e : Event) (c : Ctx R.BodyTy) (a : AState R.BodyTy)
    (x : RPlace R.BodyTy) (ty : R.BodyTy) (change : WindowChange) (xl : Loc R.BodyTy)
    (val : Valuation) (s : Store) (act : ActId) : Prop :=
  ∃ n st fr input evs, n < j ∧ CheckedRow w src code env ms n st fr c input evs ∧
    idx = (ms n).trace.size ∧ (ms (n+1)).trace[idx]? = some e ∧ e.strand = st.id ∧
    val = w.ownVal (ms n) fr ∧ s = (ms n).store ∧ act = fr.act ∧
    WindowIn c input evs ts support a x ty change xl val s act

#print axioms matchAt
#print axioms WindowTransfer.noDirect
#print axioms WindowTransfer.nonempty

end Kernel.MemberEntry
