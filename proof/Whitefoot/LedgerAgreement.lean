module

public import Whitefoot.ReferenceLedger

/-!
# Two ledgers that agree beside other activations (REF-1)

A ledger keeps what the reference variables of each activation were last bound
to. Two ledgers that differ only in activations out of a strand's reach
(`Ledger.Agree`) still do after the same step of that strand from two
machines that hold the same of what the step's ledger reads
(`Ledger.Agree.stepFrame`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over the ledger.
-/

@[expose] public section


namespace Kernel

variable {gone : ActId → Prop} {L K L' K' : Ledger} {w : RefFlow} {f : Frame SourcePt} {st t : Store}
  {c : SiteCode} {m n m' n' : Machine SourcePt} {act : ActId}

/-! ## The members a step adds, by their strands -/

theorem firstAmong_lookup (ms : List (StrandId × MemberKey)) (act : ActId) :
    firstAmong ms act = (act.2 == 0 && (ms.lookup act.1).isSome) := by
  unfold firstAmong
  congr 1
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    obtain ⟨x, k⟩ := e
    show (x == act.1 || ms.any (·.1 == act.1)) =
      (match act.1 == x with
        | true => some k
        | false => ms.lookup act.1).isSome
    by_cases eq : act.1 = x
    · rw [beq_iff_eq.mpr eq, beq_iff_eq.mpr eq.symm]
      rfl
    · rw [beq_eq_false_iff_ne.mpr eq, beq_eq_false_iff_ne.mpr (Ne.symm eq)]
      exact ih

namespace Ledger

/-! ## Agreement in one activation, and in all but some -/

/-- Two ledgers keep the same of an activation. -/
structure SameAt (act : ActId) (L K : Ledger) : Prop where
  refs : ∀ r, K.refs act r = L.refs act r
  headers : ∀ key, K.headers act key = L.headers act key
  saved : ∀ key, K.saved act key = L.saved act key
  owed : K.owed act = L.owed act
  opened : K.opened act = L.opened act

/-- Two ledgers keep the same of every activation but the ones `gone`. -/
def Agree (gone : ActId → Prop) (L K : Ledger) : Prop := ∀ act, ¬ gone act → SameAt act L K

theorem Agree.refl (gone : ActId → Prop) (L : Ledger) : Agree gone L L :=
  fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

private theorem Agree.choice {p : Prop} [Decidable p] (yes : p → Agree gone L K) (no : ¬ p → Agree gone L' K') :
    Agree gone (if p then L else L') (if p then K else K') := by
  by_cases h : p
  · rw [if_pos h, if_pos h]
    exact yes h
  · rw [if_neg h, if_neg h]
    exact no h

private theorem chosen {A : Type} {p q : Prop} [Decidable p] [Decidable q] (same : q ↔ p) {a b a' b' : A}
    (yes : a' = a) (no : b' = b) : (if q then a' else b') = if p then a else b := by
  by_cases h : p
  · rw [if_pos h, if_pos (same.mpr h), yes]
  · rw [if_neg h, if_neg fun k => h (same.mp k), no]

private theorem tested {p q : Prop} [Decidable p] [Decidable q] (same : q ↔ p) {b b' : Bool} (eq : b' = b) :
    (decide q && b') = (decide p && b) := by
  rw [eq, decide_eq_decide.mpr same]

theorem SameAt.now (h : SameAt act L K) (d : FnReads) : K.now d act = L.now d act := by
  funext r
  unfold Ledger.now
  rw [h.refs r]

/-! ## The parts of a step -/

theorem Agree.leave (A : Agree gone L K) (here : ¬ gone f.act) : Agree gone (L.leave w f) (K.leave w f) := by
  intro act kept
  have h := A act kept
  have now := (A f.act here).now w.reads
  refine ⟨fun r => ?_, fun key => ?_, fun key => ?_, h.owed, h.opened⟩
  · show (if act = f.act then _ else _) = if act = f.act then _ else _
    exact chosen Iff.rfl (by rw [now]) (h.refs r)
  · show (if act = f.act then _ else _) = if act = f.act then _ else _
    exact chosen Iff.rfl (by rw [now, h.headers key]) (h.headers key)
  · show (act == f.act && Option.isSome _ || _) = (act == f.act && Option.isSome _ || _)
    rw [now, h.saved key]

private theorem binds_same {x : FlowNode} {now : String → LastBound}
    (counts : countIn t f = countIn st f) (r : String) : w.binds x t f now r = w.binds x st f now r := by
  unfold RefFlow.binds TargetPlace.counted
  rw [counts]

private theorem Agree.ordinary (A : Agree gone L K) (here : ¬ gone f.act) (counts : countIn t f = countIn st f) :
    Agree gone (L.ordinary w f st) (K.ordinary w f t) := by
  intro act kept
  have h := A act kept
  have left := A.leave (w := w) here act kept
  have now := (A f.act here).now w.reads
  refine ⟨fun r => ?_, left.headers, left.saved, left.owed, left.opened⟩
  show (if act = f.act then _ else _) = if act = f.act then _ else _
  exact chosen Iff.rfl (by rw [now, binds_same counts]) (h.refs r)

private theorem Agree.deliver {v : MemberAt} {own : ActId} (A : Agree gone L K) (here : ¬ gone own)
    (held : ∀ r, t.get? (Place.binding own r) = st.get? (Place.binding own r)) :
    Agree gone (L.deliver v own st) (K.deliver v own t) := by
  have same : ∀ r, v.delivers own t r = v.delivers own st r := by
    intro r
    unfold MemberAt.delivers
    rw [held r]
  have at_ := A own here
  have sends : ∀ b key, K.sendsHeader v own t b key = L.sendsHeader v own st b key := by
    intro b key
    unfold Ledger.sendsHeader
    rw [at_.saved key]
    congr 2
    funext r
    rw [same r, at_.refs r]
  intro act kept
  have h := A act kept
  refine ⟨fun r => ?_, fun key => ?_, fun key => ?_, ?_, h.opened⟩
  · have given : ∀ (M : Ledger) (s : Store), (M.deliver v own s).refs act r =
        if act = v.owner own r ∧ v.delivers own s r = true then M.refs own r else M.refs act r := fun _ _ => rfl
    rw [given, given]
    exact chosen (by rw [same r]) (at_.refs r) (h.refs r)
  · have given : ∀ (M : Ledger) (s : Store), (M.deliver v own s).headers act key =
        if M.sendsHeader v own s act key = true then M.headers own key else M.headers act key := fun _ _ => rfl
    rw [given, given]
    exact chosen (by rw [sends act key]) (at_.headers key) (h.headers key)
  · show (K.sendsHeader v own t act key || K.saved act key) = (L.sendsHeader v own st act key || L.saved act key)
    rw [sends act key, h.saved key]
  · show (if act = own then none else K.owed act) = if act = own then none else L.owed act
    rw [h.owed]

private theorem Agree.row (A : Agree gone L K) (here : ¬ gone f.act) (counts : countIn t f = countIn st f)
    (held : ∀ r, t.get? (Place.binding f.act r) = st.get? (Place.binding f.act r)) :
    Agree gone (L.row c w f st) (K.row c w f t) := by
  have plain := A.ordinary (w := w) here counts
  unfold Ledger.row
  cases c.siteAt f.point with
  | some site => exact Agree.choice (fun _ => A) fun _ => A.leave here
  | none =>
    cases f.point.caller with
    | none => exact plain
    | some caller =>
      cases caller with
      | call _ => exact plain
      | launch _ _ _ => exact plain
      | member v =>
        refine Agree.choice (fun _ => ?_) fun _ => plain
        rw [(A f.act here).owed]
        cases L.owed f.act with
        | none => exact A
        | some _ => exact A.deliver here held

/-! ## A step -/

/-- After the row of a frame two ledgers agree where they did, if the two
machines have the same activations there, the frame reads the same numbers, its
own bindings hold the same and the step adds the same members. -/
theorem Agree.stepFrame {flow : SourcePt → Option RefFlow} (A : Agree gone L K) (here : ¬ gone f.act)
    (acts : ∀ act, ¬ gone act → (act ∈ n.store.acts ↔ act ∈ m.store.acts))
    (counts : countIn n.store f = countIn m.store f)
    (held : ∀ r, n.store.get? (Place.binding f.act r) = m.store.get? (Place.binding f.act r))
    (born : n'.members.drop n.members.length = m'.members.drop m.members.length) :
    Agree gone (L.stepFrame c flow m f m') (K.stepFrame c flow n f n') := by
  intro act kept
  have h := A act kept
  have at_ := acts act kept
  unfold Ledger.stepFrame
  cases flow f.point with
  | none =>
    dsimp only
    exact ⟨fun r => chosen at_ (h.refs r) rfl, fun key => chosen at_ (h.headers key) rfl,
      fun key => tested at_ (h.saved key), chosen at_ h.owed rfl, chosen at_ h.opened rfl⟩
  | some w =>
    have row := A.row (c := c) (w := w) here counts held act kept
    have left := A.leave (w := w) here f.act here
    dsimp only
    rw [born]
    exact ⟨fun r => chosen at_ (row.refs r) (chosen Iff.rfl (left.refs r) rfl),
      fun key => chosen at_ (row.headers key) (chosen Iff.rfl (left.headers key) rfl),
      fun key => tested at_ (row.saved key), chosen at_ row.owed rfl,
      chosen at_ h.opened (chosen Iff.rfl (A f.act here).opened rfl)⟩

/-- Away from a guard a step leaves the state roots as the last entry did. -/
theorem entered_run {flow : SourcePt → Option RefFlow} {y : StrandId} {act : ActId}
    (run : ∀ x, m.strand? y = some x → x.mode = .run) : L.entered flow m (.strand y) m' act = L.opened act := by
  unfold Ledger.entered
  dsimp only
  cases look : m.strand? y with
  | none => rfl
  | some x =>
    cases m'.strand? y with
    | none => rfl
    | some z =>
      dsimp only
      rw [run x look] <;> rfl

/-- After a step of a strand that tests no guard two ledgers agree where they
did, by the same conditions on the frame whose row it runs. -/
theorem Agree.step {y : StrandId} (A : Agree gone L K) (ended : n'.ended = m'.ended)
    (strand : n.strand? y = m.strand? y) (run : ∀ x, m.strand? y = some x → x.mode = .run)
    (acts : ∀ act, ¬ gone act → (act ∈ n.store.acts ↔ act ∈ m.store.acts))
    (row : ∀ f, rowFrame? m (.strand y) = some f → ¬ gone f.act ∧ countIn n.store f = countIn m.store f ∧
      ∀ r, n.store.get? (Place.binding f.act r) = m.store.get? (Place.binding f.act r))
    (born : n'.members.drop n.members.length = m'.members.drop m.members.length) :
    Agree gone (L.step c m (.strand y) m') (K.step c n (.strand y) n') := by
  have frame : rowFrame? n (.strand y) = rowFrame? m (.strand y) := by
    unfold rowFrame?
    dsimp only
    rw [strand]
  unfold Ledger.step Ledger.stepIn
  rw [ended, frame]
  refine Agree.choice (fun _ => ?_) fun _ => A
  cases at_ : rowFrame? m (.strand y) with
  | none =>
    intro act kept
    have h := A act kept
    refine ⟨h.refs, h.headers, h.saved, h.owed, ?_⟩
    show K.entered _ n (.strand y) n' act = L.entered _ m (.strand y) m' act
    rw [entered_run run, entered_run (by rw [strand]; exact run), h.opened]
  | some f =>
    obtain ⟨here, counts, held⟩ := row f at_
    exact A.stepFrame here acts counts held born

#print axioms Agree.step

end Ledger

end Kernel
