import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block G (#820, #934): consequences of frame agreement

The proofs of `ConsumedNotReused`, `ValidReferenceExists`,
`HeaderSummaryCovers`, `StaticValidityIsRefValid` and `NoReferenceInValues`,
the edge half of `ReleaseWalkOrder` and the statements and shared lemmas
for the other parts of block G.
`research/investigations/spec-redesign/LEAN-L4.md` gives the blocks and what
each may take as a premise.
-/

namespace Kernel

/-! ## The interfaces between the remaining parts -/

/-- A referenced binding has a valid holder. A projection of an owned
binding requires it live. A whole binding can be reinitialized [OWN-17]. -/
def placeReady {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : Prop :=
  (∀ x, holderOf c p = some x →
    ∃ h, a.holders.find? (·.name == x) = some h ∧ h.invalid = none) ∧
  (∀ x, ownRoot c p = some x → p.steps ≠ [] → x ∈ a.live)

/-- The first event is checked in the entry state, whether its row
succeeds or gets stuck. This includes its source operands and substituted
writes [REF-1, REF-2, OWN-17]. -/
def FirstEventReady : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (fn j : Nat), R.runs m st f fn j →
    ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
      R.stateAt fn j = some a →
      ∀ e ∈ node.evs.head?.toList, ∀ p ∈ e.places, placeReady (ctxAt R.tc (R.pr fn) b j) a p

/-- No two releases of one edge have the same place. -/
def DistinctReleases : Prop := OnReleaseEdge fun _ rel => (rel.map (·.1)).Nodup

/-- The row leaves a value at each place to be released. -/
def OccupiedReleases : Prop := OnReleaseEdge fun store rel => ∀ pw ∈ rel, store.holds pw.1 = true

theorem releaseFixedPerEdge_of_parts (hd : DistinctReleases) (ho : OccupiedReleases) :
    ReleaseFixedPerEdge := by
  intro C P Ty _ _ R m st f fn j hr he store es ctl rel hrow hc
  exact ⟨hd C P Ty R m st f fn j hr he store es ctl rel hrow hc,
    ho C P Ty R m st f fn j hr he store es ctl rel hrow hc⟩

/-! ## The type of a present field or slot -/

section
variable {Ty : Type} {tc : TypeCells Ty} {n : Nat}

/-- A part the type list asks for is exempt or holds a value fitting its type. -/
theorem partsFitF_at {F : Ty → Owned → List Path → Bool} {ps : List Path} :
    ∀ (k : Nat) (fs : List Ty) (parts : Parts) (i : Nat) (ft : Ty),
    partsFitF F ps k fs parts = true → fs[i]? = some ft →
    (pathsUnder ps (k + i)).contains [] = true ∨
      ∃ w, parts.get? i = some (some w) ∧ F ft w (pathsUnder ps (k + i)) = true
  | _, [], _, _, _, _, hi => by simp at hi
  | _, _ :: _, .nil, _, _, h, _ => by simp [partsFitF] at h
  | k, t :: ts, .full w rest, 0, ft, h, hi => by
    simp only [partsFitF, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rcases h.1 with e | f
    · exact .inl (by simpa using e)
    · exact .inr ⟨w, rfl, by simpa using f⟩
  | k, t :: ts, .vacant rest, 0, ft, h, _ => by
    simp only [partsFitF, Bool.and_eq_true] at h
    exact .inl (by simpa using h.1)
  | k, t :: ts, .full w rest, i + 1, ft, h, hi => by
    simp only [partsFitF, Bool.and_eq_true] at h
    have := partsFitF_at (k + 1) ts rest i ft h.2 (by simpa using hi)
    rw [show k + 1 + i = k + (i + 1) by omega] at this
    simpa [Parts.get?] using this
  | k, t :: ts, .vacant rest, i + 1, ft, h, hi => by
    simp only [partsFitF, Bool.and_eq_true] at h
    have := partsFitF_at (k + 1) ts rest i ft h.2 (by simpa using hi)
    rw [show k + 1 + i = k + (i + 1) by omega] at this
    simpa [Parts.get?] using this

/-- A slot that holds a value is exempt or fits. -/
theorem slotsFitF_at {F : Owned → List Path → Bool} {ps : List Path} :
    ∀ (k : Nat) (parts : Parts) (i : Nat) (w : Owned),
    slotsFitF F ps k parts = true → parts.get? i = some (some w) →
    (pathsUnder ps (k + i)).contains [] = true ∨ F w (pathsUnder ps (k + i)) = true
  | _, .nil, _, _, _, hw => by simp [Parts.get?] at hw
  | _, .vacant _, 0, _, _, hw => by simp [Parts.get?] at hw
  | k, .full w' rest, 0, w, h, hw => by
    simp only [Parts.get?, Option.some.injEq] at hw
    subst hw
    simp only [slotsFitF, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with e | f
    · exact .inl (by simpa using e)
    · exact .inr (by simpa using f)
  | k, .vacant rest, i + 1, w, h, hw => by
    simp only [slotsFitF] at h
    have := slotsFitF_at (k + 1) rest i w h (by simpa [Parts.get?] using hw)
    rwa [show k + 1 + i = k + (i + 1) by omega] at this
  | k, .full _ rest, i + 1, w, h, hw => by
    simp only [slotsFitF, Bool.and_eq_true] at h
    have := slotsFitF_at (k + 1) rest i w h.2 (by simpa [Parts.get?] using hw)
    rwa [show k + 1 + i = k + (i + 1) by omega] at this

/-- A part that holds a value has a type in the list. -/
theorem partsFitF_ty {F : Ty → Owned → List Path → Bool} {ps : List Path} :
    ∀ (k : Nat) (fs : List Ty) (parts : Parts) (i : Nat) (w : Owned),
    partsFitF F ps k fs parts = true → parts.get? i = some (some w) → ∃ ft, fs[i]? = some ft
  | _, t :: _, _, 0, _, _, _ => ⟨t, by simp⟩
  | _, [], .nil, _, _, _, hw => by simp [Parts.get?] at hw
  | _, [], .full _ _, _, _, h, _ => by simp [partsFitF] at h
  | _, [], .vacant _, _, _, h, _ => by simp [partsFitF] at h
  | _, _ :: _, .nil, _ + 1, _, h, _ => by simp [partsFitF] at h
  | k, _ :: ts, .full _ rest, i + 1, w, h, hw => by
    simp only [partsFitF, Bool.and_eq_true] at h
    simpa using partsFitF_ty (k + 1) ts rest i w h.2 (by simpa [Parts.get?] using hw)
  | k, _ :: ts, .vacant rest, i + 1, w, h, hw => by
    simp only [partsFitF, Bool.and_eq_true] at h
    simpa using partsFitF_ty (k + 1) ts rest i w h.2 (by simpa [Parts.get?] using hw)

theorem part_fit {ts : List Ty} {ps : Parts} {k i : Nat} {v : Owned}
    (h : partsFitF (fitsF tc n) [] k ts ps = true) (hg : ps.get? i = some (some v)) :
    ∃ t, ts[i]? = some t ∧ fitsF tc n t v [] = true := by
  obtain ⟨t, ht⟩ := partsFitF_ty k ts ps i v h hg
  rcases partsFitF_at k ts ps i t h ht with ex | ⟨w, hw, f⟩
  · simp [pathsUnder] at ex
  · rw [hg] at hw
    simp only [Option.some.injEq] at hw
    subst hw
    exact ⟨t, ht, by simpa [pathsUnder] using f⟩

theorem slot_fit {e : Ty} {ps : Parts} {k i : Nat} {v : Owned}
    (h : slotsFitF (fitsF tc n e) [] k ps = true) (hg : ps.get? i = some (some v)) :
    fitsF tc n e v [] = true := by
  rcases slotsFitF_at k ps i v h hg with ex | f
  · simp [pathsUnder] at ex
  · simpa [pathsUnder] using f

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## The running frame agrees -/

/-- The row and static checks used at a single running frame. -/
def Realized.RunningAt (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (fn j : Nat) : Prop :=
  RealizesOn (· = m) (fun _ _ _ => False) R.code R.env R.tc R.pr R.prog R.nodeOf R.val ∧
  (∃ s, RunningFrame R.code R.env m s st f) ∧ R.nodeOf f.point = some (fn, j)

theorem Realized.RunningAt.of_runs {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.runs m st f fn j) : R.RunningAt m st f fn j :=
  ⟨hr.1.1.mono (fun _ eq => .inr ⟨trivial, eq⟩) (fun _ _ _ h => False.elim h), hr.2⟩

theorem Realized.RunningAt.of_row {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} {s : StrandId} (checks : R.Static) (row : R.RealizesAt m)
    (run : RunningFrame R.code R.env m s st f) (point : R.nodeOf f.point = some (fn, j)) :
    R.RunningAt m st f fn j :=
  ⟨checks.realizes (by rintro _ rfl; exact row) (fun _ _ _ h => False.elim h), ⟨s, run⟩, point⟩

/-- At a running frame of a realized run, the frame agrees with the analysis's
state on entry to its node, with no place exempt. -/
theorem Realized.RunningAt.agrees {R : Realized C P Ty} {m : Machine P} {st : Strand P}
    {f : Frame P} {fn j : Nat} (hr : R.RunningAt m st f fn j) (frames : R.AllAgree m) {b : Body Ty} {a : AState Ty}
    (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true := by
  obtain ⟨_, ⟨s, hrun⟩, hnode⟩ := hr
  obtain ⟨_, hstacks⟩ := frames
  obtain ⟨_, hend, hs, hpend, hmode, rest, hfr⟩ := hrun
  have hstack := hstacks hend s st hs
  rw [Strand.awaited_run hmode, hpend, hfr] at hstack
  rw [hfr]
  simp only [Realized.StackAgrees, pendingPlaces, List.filterMap_nil] at hstack
  obtain ⟨⟨fn', j', b', a', hn', hb', ha', hag⟩, _⟩ := hstack
  rw [hnode] at hn'
  simp only [Option.some.injEq, Prod.mk.injEq] at hn'
  obtain ⟨rfl, rfl⟩ := hn'
  rw [hb] at hb'
  rw [ha] at ha'
  simp only [Option.some.injEq] at hb' ha'
  subst hb' ha'
  exact hag

theorem frameAgrees_running (hF : FramesAgree) {R : Realized C P Ty} {m : Machine P} {st : Strand P}
    {f : Frame P} {fn j : Nat} (hr : R.runs m st f fn j) {b : Body Ty} {a : AState Ty}
    (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true :=
  (Realized.RunningAt.of_runs hr).agrees (hF C P Ty R m hr.1) hb ha

/-- A reference variable the static judgment holds valid on entry to a node
is a holder of the analysis's state there with no invalidating event. -/
theorem staticValid_holder {R : Realized C P Ty} {fn j : Nat} {an : Analysis Ty} {r : String}
    (han : R.analysis fn = some an) (hv : staticValid an j r = true) :
    ∃ b a h, R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧ h ∈ a.holders ∧ h.name = r ∧
      h.invalid = none := by
  unfold Realized.analysis at han
  cases hb : R.prog[fn]? with
  | none => rw [hb] at han; simp at han
  | some b =>
    rw [hb] at han
    simp only [Option.map_some, Option.some.injEq] at han
    subst han
    unfold staticValid at hv
    cases hs : (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? with
    | none => simp [hs] at hv
    | some o =>
      cases o with
      | none => simp [hs] at hv
      | some a =>
        simp only [hs, Option.bind_some, id] at hv
        cases hh : a.holders.find? (·.name == r) with
        | none => simp [hh] at hv
        | some h =>
          simp only [hh] at hv
          refine ⟨b, a, h, rfl, Realized.stateAt_of hb hs, List.mem_of_find?_eq_some hh, ?_, ?_⟩
          · have := List.find?_some hh
            simpa using this
          · simpa using hv

omit [DecidableEq Ty] in
/-- A location that holds a reference selects each of its places. -/
theorem locHolds_concretizesB {tc : TypeCells Ty} {val : Valuation} {store : Store} {act : ActId}
    {l : Loc Ty} {ts : List Place} {base : Option RunBase} (h : locHolds tc val store act l ts base = true) :
    ∀ q ∈ ts, concretizesB tc val store act l q = true := by
  intro q hq
  have hs : locSelects tc val store act l ts base = true := by
    unfold locHolds at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  cases l with
  | path p =>
    simp only [locSelects] at hs
    simp only [concretizesB]
    cases hc : concretize tc val store act p with
    | none => simp [hc] at hs
    | some sel =>
      cases sel with
      | one q' =>
        simp only [hc, Sel.matchesCapture, Bool.and_eq_true, beq_iff_eq] at hs
        rw [hs.1] at hq
        simp only [List.mem_singleton] at hq
        subst hq
        simp [Sel.places]
      | elems b es =>
        simp only [hc] at hs
        have hb : base = some b := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hs).2
        have hprefix := Sel.matchesCapture_prefix (x := .elems b ts) (walk := .elems b es)
          (steps := p.steps) (by simpa only [Sel.places, Sel.base?, ← hb] using hs)
        have mem : q ∈ es := hprefix.places_subset hq
        simp [Sel.places, mem]
  | cover a t s _ =>
    simp only [locSelects, Bool.and_eq_true, List.all_eq_true] at hs
    exact hs.1 q hq

/-- The code of a run realizes the accepted program as far as the machine. -/
theorem realizes_of_runs {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P} {fn j : Nat}
    (hr : R.runs m st f fn j) :
    RealizesOn (UpTo R.code R.env m) (Crossed R.code R.env m) R.code R.env R.tc R.pr R.prog R.nodeOf R.val := by
  obtain ⟨hp, _, _⟩ := hr
  unfold Realized.premises RunPremises at hp
  exact hp.1

/-- A running frame's step is judged against its node: the node's context,
the analysis's state on entry to it and the node itself (`nodeAt?`), since a
step at a node `nodeAt?` does not give realizes nothing. -/
theorem Realized.RunningAt.node {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P} {fn j : Nat}
    (hr : R.RunningAt m st f fn j) : ∃ c st0 node, nodeAt? R.tc R.prog R.pr fn j = some (c, st0, node) := by
  have hreal := hr.1
  obtain ⟨_, ⟨s, hrun⟩, hnode⟩ := hr
  obtain ⟨fn', j', hn', hrz⟩ := realizes_at hreal hrun (fun _ => rfl)
  rw [hnode] at hn'
  simp only [Option.some.injEq, Prod.mk.injEq] at hn'
  obtain ⟨rfl, rfl⟩ := hn'
  unfold stepRealizes stepRealizesAt at hrz
  cases h : nodeAt? R.tc R.prog R.pr fn j with
  | none => simp [h] at hrz
  | some x =>
    obtain ⟨c, st0, node⟩ := x
    exact ⟨c, st0, node, rfl⟩

theorem nodeAt_running {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P} {fn j : Nat}
    (hr : R.runs m st f fn j) : ∃ c st0 node, nodeAt? R.tc R.prog R.pr fn j = some (c, st0, node) :=
  (Realized.RunningAt.of_runs hr).node

/-- Apply the node acceptance theorem to any occurrence in a running
frame, in particular the first event or the final formation. -/
theorem Realized.RunningAt.accepted {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.RunningAt m st f fn j) {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (he : node.evs = pre ++ (e :: post)) :
    let c := ctxAt R.tc (R.pr fn) b j
    (evStep c (pre.foldl (fun s x => (evStep c s x).1) a) e).2 = [] := by
  have hat : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) := by
    simp [nodeAt?, hb, Realized.ins_of_stateAt hb ha, hn, ctxAt]
  exact event_not_rejected (hr.1).1 hat pre e post he

theorem running_event_not_rejected {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.runs m st f fn j) {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (he : node.evs = pre ++ (e :: post)) :
    let c := ctxAt R.tc (R.pr fn) b j
    (evStep c (pre.foldl (fun s x => (evStep c s x).1) a) e).2 = [] :=
  (Realized.RunningAt.of_runs hr).accepted hb hn ha pre e post he

/-- The program premise supplies step typing for all the operands
of the event, even when its row gets stuck. -/
theorem stepsTyped_of_callsTyped {tc : TypeCells Ty} {prog : OwnProgram Ty} {fn : Nat}
    {b : Body Ty} {node : Node Ty} {e : Ev Ty} {p : RPlace Ty}
    (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hn : node ∈ b.nodes) (he : e ∈ node.evs) (hp : p ∈ e.places) :
    stepsTyped tc b p = true :=
  (callsTyped_at ht hb hn he).2.1 p hp

/-- A slot path supplies both its root and the typing of every step
needed to carry a value's shape down the path. -/
theorem slot_path_typed {tc : TypeCells Ty} {b : Body Ty} {p : RPlace Ty}
    (ht : stepsTyped tc b p = true) (hs : p.steps.any StepR.isSlot = true) :
    slotRootTyped b p = true ∧ ∀ n, n < p.steps.length → slotStepTyped tc b p n = true := by
  simpa [stepsTyped, hs, List.all_eq_true] using ht

/-- A slot step has an element-bearing base. Its tag is the type of
that base whenever a fresh descriptor is needed. -/
theorem slot_base_typed {tc : TypeCells Ty} {b : Body Ty} {p : RPlace Ty}
    {n : Nat} {s : StepR Ty} {u : Ty} (ht : slotStepTyped tc b p n = true)
    (hs : p.steps[n]? = some s) (hu : s.baseTy? = some u) :
    ∃ t, b.placeTy tc (p.take n) = some t ∧ (tc.elem t).isSome = true ∧
      ((p.take n).formsRange = true ∨ t = u) := by
  cases h : b.placeTy tc (p.take n) with
  | none => simp [slotStepTyped, hs, h] at ht
  | some t =>
    refine ⟨t, rfl, ?_⟩
    cases s <;> simp [StepR.baseTy?] at hu <;> subst u <;>
      simp only [slotStepTyped, hs, h, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht <;>
      first | exact ht | exact ⟨ht.1.1, Or.inr ht.1.2⟩ | exact ⟨ht.1, ht.2.imp_right And.left⟩

omit [DecidableEq Ty] in
/-- At a local holder or a parameter entry, a fitting selection of a
descriptor type gives the single place needed by `selStep`. -/
theorem one_of_descriptor_fit {tc : TypeCells Ty} {store : Store} {holes : List Place}
    {t : Ty} {sel : Option Sel} (h : selFitsExcept tc store holes t sel = true)
    (hd : tc.window t = true ∨ 0 < tc.pageSize t ∨ tc.segmented t = true) :
    ∃ q, sel = some (.one q) ∧ holdsFitExcept tc store t q holes = true := by
  cases sel with
  | none => simp [selFitsExcept] at h
  | some s =>
    cases s with
    | one q => exact ⟨q, rfl, h⟩
    | elems _ _ =>
      have he : tc.rangeElem? t = none := by
        unfold TypeCells.rangeElem?
        exact ite_eq_left (Or.inl hd)
      simp [selFitsExcept, he] at h

omit [DecidableEq Ty] in
private theorem select_none (tc : TypeCells Ty) (v : Valuation) (s : Store) (rest : List (StepR Ty)) :
    rest.foldl (ovStep tc v s) none = none := by
  induction rest with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [DecidableEq Ty] in
/-- Successful resolution through a reference reads the same captured
target as the leading referent step of `concretize`. On a non-reference
value `selStep` can keep the place while `resolvePlace` fails. -/
theorem concretize_of_resolvePlace {tc : TypeCells Ty} {b : Body Ty} {v : Valuation}
    {s : Store} {act : ActId} {p : RPlace Ty} {sel : Sel}
    (h : resolvePlace tc b v s act p = some sel) : concretize tc v s act p = some sel := by
  rcases p with ⟨root, steps⟩
  cases root with
  | refParam | constant | state => exact h
  | binding x =>
    cases steps with
    | nil => exact h
    | cons step rest =>
      cases step <;> try exact h
      simp only [resolvePlace, resolvePlaceWith, List.lookup] at h
      split at h
      · change rest.foldl (ovStep tc v s)
          (selStep tc v s (.one ⟨.binding act x, []⟩) .deref) = some sel
        rw [selStep, Store.get?_root]
        cases hv : s.root? (.binding act x) with
        | none =>
          rw [hv] at h
          cases (select_none tc v s rest).symm.trans h
        | some held =>
          rw [hv] at h
          cases held with
          | owned => cases (select_none tc v s rest).symm.trans h
          | ref | range => exact h
      · exact h

/-- A node `nodeAt?` gives is formed, in a formed program (`programFormed`). -/
theorem nodeFormed_of_programFormed {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn j : Nat} {c : Ctx Ty} {st0 : AState Ty} {node : Node Ty} (hf : programFormed tc pr prog = true)
    (h : nodeAt? tc prog pr fn j = some (c, st0, node)) : nodeFormed c st0 node.evs = true := by
  obtain ⟨b, hb, hs, hn, rfl⟩ := nodeAt?_some h
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  unfold programFormed at hf
  simp only [Bool.and_eq_true] at hf
  replace hf := hf.1.1.1.1
  unfold programNodesFormed at hf
  simp only [List.all_eq_true, List.mem_range] at hf
  have h1 := hf fn hfn
  simp only [hb, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 j hj
  simp only [hs, hn, Option.bind_some, id] at h2
  exact h2

omit [DecidableEq Ty] in
/-- A place a frame's live own-mode binding fits, with no place exempt, holds
a value. -/
theorem holds_of_holdsFitExcept_nil {tc : TypeCells Ty} {store : Store} {t : Ty} {q : Place}
    (h : holdsFitExcept tc store t q [] = true) : store.holds q = true := by
  unfold holdsFitExcept at h
  simp only [exemptUnder, List.filterMap_nil] at h
  unfold Store.holds
  revert h
  cases store.get? q with
  | none => simp
  | some held => simp

omit [DecidableEq Ty] in
/-- The release at index `k` of a scope exit whose releases match a node's
(`releasesMatch`) is at the node's release at that index, and walks the value
it holds by the walk of that release's type. -/
theorem releasesMatch_at {tc : TypeCells Ty} {val : Valuation} {store : Store} {act : ActId} :
    ∀ {ls : List (Loc Ty × Ty)} {rs : List (Place × (Owned → List ObjId))} {k : Nat} {q : Place}
      {w : Owned → List ObjId}, releasesMatch tc val store act ls rs = true → rs[k]? = some (q, w) →
      ∃ l t, ls[k]? = some (l, t) ∧ concretizesB tc val store act l q = true ∧
        ∀ v, store.get? q = some (.owned v) → w v = releaseWalk tc t v
  | [], [], _, _, _, _, hk => by simp at hk
  | [], _ :: _, _, _, _, h, _ => by simp [releasesMatch] at h
  | _ :: _, [], _, _, _, h, _ => by simp [releasesMatch] at h
  | (l, t) :: ls, (q', w') :: rs, k, q, w, h, hk => by
    unfold releasesMatch at h
    simp only [Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      refine ⟨l, t, by simp, h.1.1, fun v hv => ?_⟩
      have h2 := h.1.2
      rw [hv] at h2
      simpa using h2
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk ⊢
      exact releasesMatch_at h.2 hk

/-- Each concrete release corresponds to the static location and type
at the same index. Selection is in the store left by the row. Only the
walk equality requires that the selected place hold an owned value. -/
theorem Realized.RunningAt.release {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.RunningAt m st f fn j) {store : Store} {evs : List RowEvent} {ctl : Control P}
    {rel : List (Place × (Owned → List ObjId))} (hres : R.result m st f = .ok store evs ctl)
    (hc : ctl.exitReleases = some rel) {b : Body Ty} {node : Node Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a) :
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
        concretizesB R.tc (R.val m f) store f.act l q = true ∧
        ∀ v, store.get? q = some (.owned v) → w v = releaseWalk R.tc t v := by
  intro k q w hk
  have hreal := hr.1
  obtain ⟨_, ⟨s, hrun⟩, hnode⟩ := hr
  obtain ⟨fn', j', hfj, hrz⟩ := realizes_at hreal hrun (fun _ => rfl)
  rw [hnode] at hfj
  simp only [Option.some.injEq, Prod.mk.injEq] at hfj
  obtain ⟨rfl, rfl⟩ := hfj
  unfold Realized.result at hres
  rw [hres] at hrz
  obtain ⟨c, st0, node', hat, hacts, _⟩ := stepRealizes_ok hrz
  obtain ⟨b', hb', hs, hn', hcq⟩ := nodeAt?_some hat
  have hbb : b' = b := by
    rw [hb] at hb'
    exact (Option.some.inj hb').symm
  subst b'
  have hnn : node' = node := by
    rw [hn] at hn'
    exact (Option.some.inj hn').symm
  subst node'
  have haa : st0 = a := by
    have h := Realized.stateAt_of hb hs
    rw [ha] at h
    exact (Option.some.inj h).symm
  subst st0
  have hctx : ctxAt R.tc (R.pr fn) b j = c := by rw [hcq] <;> rfl
  rw [hctx]
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  obtain ⟨l, t, hl, hsel, hw⟩ := releasesMatch_at (controlMatches_releases hacts.2 hc) hk
  subst hcq
  exact ⟨l, t, hl, hsel, hw⟩

theorem releaseAt_running {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.runs m st f fn j) {store : Store} {evs : List RowEvent} {ctl : Control P}
    {rel : List (Place × (Owned → List ObjId))} (hres : R.result m st f = .ok store evs ctl)
    (hc : ctl.exitReleases = some rel) {b : Body Ty} {node : Node Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a) :
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
        concretizesB R.tc (R.val m f) store f.act l q = true ∧
        ∀ v, store.get? q = some (.owned v) → w v = releaseWalk R.tc t v :=
  (Realized.RunningAt.of_runs hr).release hres hc hb hn ha

/-- STOR-3, line 6, on an edge: each release a realized scope exit or self-tail transfer carries
walks the value it releases by the derived walk of the type of the node's
release at its index, the second conjunct of `ReleaseWalkOrder`. -/
theorem releaseWalkOrder_edges {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.runs m st f fn j) {store : Store} {evs : List RowEvent} {ctl : Control P}
    {rel : List (Place × (Owned → List ObjId))} (hres : R.result m st f = .ok store evs ctl)
    (hc : ctl.exitReleases = some rel) {b : Body Ty} {node : Node Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a) :
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
        ∀ v, store.get? q = some (.owned v) → w v = releaseWalk R.tc t v := by
  intro k q w hk
  obtain ⟨l, t, hl, _, hw⟩ := releaseAt_running hr hres hc hb hn ha k q w hk
  exact ⟨l, t, hl, hw⟩

/-! ## The statements -/

/-- OWN-1 and OWN-17: every binding the judgment holds live on entry to a
node is an own-mode binding of the body (`nodeFormed`), which the frame
invariant fits to its type, so it holds a value. -/
theorem Realized.RunningAt.held {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.RunningAt m st f fn j) (frames : R.AllAgree m)
    (a : AState Ty) (x : String) (ha : R.stateAt fn j = some a) (hx : x ∈ a.live) :
    m.store.holds (Place.binding f.act x) = true := by
  obtain ⟨c, st0, node, hat⟩ := hr.node
  have hformed := nodeFormed_of_programFormed (by
    have h := hr.1
    unfold RealizesOn at h
    exact h.2.1) hat
  obtain ⟨b, hb, hs, _, rfl⟩ := nodeAt?_some hat
  have ha' : R.stateAt fn j = some st0 := Realized.stateAt_of hb hs
  rw [ha] at ha'
  simp only [Option.some.injEq] at ha'
  subst ha'
  unfold nodeFormed at hformed
  simp only [Bool.and_eq_true, List.all_eq_true] at hformed
  have hown := hformed.2 x hx
  simp only [Body.isOwn] at hown
  cases hd : b.decl? x with
  | none => simp [hd] at hown
  | some d =>
    obtain ⟨t, md⟩ := d
    simp [hd] at hown
    subst hown
    have hag := hr.agrees frames hb ha
    unfold frameAgrees fitsIn liveFit at hag
    simp only [Bool.and_eq_true, List.all_eq_true] at hag
    have hfit := hag.1.1.1.1 x hx
    simp only [hd] at hfit
    exact holds_of_holdsFitExcept_nil hfit

theorem consumedNotReused_of_framesAgree (hF : FramesAgree) : ConsumedNotReused := by
  intro C P Ty _ _ R m st f fn j hr
  exact (Realized.RunningAt.of_runs hr).held (hF C P Ty R m hr.1)

/-- REF-2, line 3: every place a reference the judgment holds valid selects
exists, by the frame invariant's clause on valid references. -/
theorem validReferenceExists_of_framesAgree (hF : FramesAgree) : ValidReferenceExists := by
  intro C P Ty _ _ R m st f fn j hr an r han hv q hq
  obtain ⟨b, a, h, hb, ha, hm, hname, hinv⟩ := staticValid_holder han hv
  obtain ⟨held, ts, hroot, hts, _, hex, _, _⟩ := holder_of_frameAgrees (frameAgrees_running hF hr hb ha) hm hinv
  rw [hname] at hroot
  unfold heldTargets at hq
  rw [hroot] at hq
  simp only [Option.bind_some, hts, Option.getD_some] at hq
  simp only [List.all_eq_true] at hex
  exact hex q hq

/-- REF-2, line 1: a reference the static judgment holds valid is valid by
the trace, by the frame invariant's clause on valid references. -/
theorem staticValidityIsRefValid_of_framesAgree (hF : FramesAgree) : StaticValidityIsRefValid := by
  intro C P Ty _ _ R m st f fn j hr an r han hv
  obtain ⟨b, a, h, hb, ha, hm, hname, hinv⟩ := staticValid_holder han hv
  obtain ⟨_, _, _, _, _, _, hvalid, _⟩ := holder_of_frameAgrees (frameAgrees_running hF hr hb ha) hm hinv
  rw [hname] at hvalid
  exact hvalid

/-- REF-1, lines 11 to 15: at a loop header, each place a reference the
header's description holds valid selects lies under one of its locations, by
the frame invariant's clause on valid references. -/
theorem headerSummaryCovers_of_framesAgree (hF : FramesAgree) : HeaderSummaryCovers := by
  intro C P Ty _ _ R m st f fn h hr b a hb _ ha hd hdm hdv q hq
  obtain ⟨held, ts, hroot, hts, hany, _, _, _⟩ := holder_of_frameAgrees (frameAgrees_running hF hr hb ha) hdm hdv
  unfold heldTargets at hq
  rw [hroot] at hq
  simp only [Option.bind_some, hts, Option.getD_some] at hq
  obtain ⟨l, hl, hlh⟩ := List.any_eq_true.mp hany
  exact ⟨l, hl, locHolds_concretizesB hlh q hq⟩

/-- REF-3: every reference a realized step writes into a root is a binding of
the step's own activation (`refBindsMatch`). -/
theorem noReferenceInValues : NoReferenceInValues := by
  intro C P Ty _ _ R m st f fn j hr store evs ctl hres r ts base hmem
  obtain ⟨hp, ⟨s, hrun⟩, _⟩ := hr
  unfold Realized.premises RunPremises at hp
  obtain ⟨hreal, _⟩ := hp
  obtain ⟨_, _, _, hrz⟩ := realizes_at hreal hrun
  unfold Realized.result at hres
  rw [hres] at hrz
  obtain ⟨c, st0, node, _, _, hleaves⟩ := stepRealizes_ok hrz
  have hrb := (stepLeaves_parts hleaves).refBindsMatch
  unfold refBindsMatch at hrb
  rcases matchRefRecords_origin (Bool.and_eq_true_iff.mp hrb).2 hmem with ⟨b, _, he, _⟩ | hx
  · exact ⟨b.name, he⟩
  · obtain ⟨x, _, _, _, he⟩ := atomicBindMatches_root hx
    exact ⟨x, he⟩

end

end Kernel
