module

public import Whitefoot.OwnProofs.AttemptsRealized
public import Whitefoot.OwnProofs.FirstAccess
public import Whitefoot.OwnProofs.RowPart

/-!
# The comparisons of a row up to a cut, access by access (part L4)

A row that stopped is known by what `attemptRealizes` says at each access it
made. `RowRun` asks the same of the whole row up to the cut, as the checks on a
completed row do (`rowCompared`, `matchRefRecords`). The lemmas here put the
one form into the other. They speak of a node's events and of two families of
snapshots that agree up to the cut: the row's own, and those of the row that
makes the same accesses and ends there (`CutRow.lean`).
-/

@[expose] public section


namespace Kernel
namespace CutRow

open AttemptsRealized RowOwners

section Records

/-- The roots a row's records bind, in order. -/
def boundRoots (es : List RowEvent) : List Root :=
  es.filterMap fun
    | .refBind r _ _ => some r
    | .access .. => none

theorem boundRoots_append (xs ys : List RowEvent) : boundRoots (xs ++ ys) = boundRoots xs ++ boundRoots ys := by
  simp only [boundRoots, List.filterMap_append]

variable {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}

/-- An access after a row's records binds nothing. -/
theorem follow_access {a : Access} {v : Option Held} : ∀ (es : List RowEvent) (bs : List (RefCapture Ty)),
    recordsFollow tc val st act bs (es ++ [.access a v]) = recordsFollow tc val st act bs es
  | [], bs => by cases bs <;> simp only [List.nil_append, recordsFollow]
  | .access b w :: es, bs => by
    simp only [List.cons_append, recordsFollow]
    exact follow_access es bs
  | .refBind r ts base :: es, [] => by
    simp only [List.cons_append, recordsFollow]
    exact follow_access es []
  | .refBind r ts base :: es, b :: bs => by
    simp only [List.cons_append, recordsFollow, follow_access es bs, follow_access es (b :: bs)]

/-- Records that bind the node's references in order are all accounted for by
them. -/
theorem match_of_follow {changed : Root → List Place → RefSupport → Bool} : ∀ (es : List RowEvent)
    (bs more : List (RefCapture Ty)), boundRoots es = bs.map (fun b => Root.binding act b.name) →
      recordsFollow tc val st act (bs ++ more) es = true → matchRefRecords tc val st act changed bs es = true
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, h, _ => by simp [boundRoots] at h
  | .access a v :: es, bs, more, h, f => by
    simp only [matchRefRecords]
    simp only [recordsFollow] at f
    exact match_of_follow es bs more h f
  | .refBind r ts base :: es, [], _, h, _ => by simp [boundRoots] at h
  | .refBind r ts base :: es, b :: bs, more, h, f => by
    have parts : r = .binding act b.name ∧ boundRoots es = bs.map (fun b => Root.binding act b.name) := by
      simpa [boundRoots] using h
    have here : (r == .binding act b.name) = true := by rw [parts.1]; exact beq_self_eq_true _
    simp only [List.cons_append, recordsFollow, here, ↓reduceIte, Bool.and_eq_true] at f
    simp only [matchRefRecords, here, ↓reduceIte, Bool.and_eq_true]
    exact ⟨f.1, match_of_follow es bs more parts.2 f.2⟩

end Records

section Pointwise
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {val : Valuation} {entry : Store} {act : ActId}

/-- `accessesHeldFrom` from what it asks at each access. -/
theorem held_of {before : Nat → Option Store} {rt : Store → Root → Option Ty} : ∀ (es prior : List RowEvent)
    (ss : List (SAccess Ty)),
    (∀ pre a v post, es = pre ++ .access a v :: post → ∀ sa, ss[(RowEvent.accesses pre).length]? = some sa →
      (before (RowEvent.accesses (prior ++ pre)).length).any
        (fun now => accessHeld c val entry now (rt now) act (prior ++ pre) a sa) = true) →
    accessesHeldFrom c val entry before rt act prior es ss = true
  | [], _, _, _ => by simp [accessesHeldFrom]
  | .refBind r ts base :: es, prior, ss, h => by
    simp only [accessesHeldFrom]
    refine held_of es _ ss fun pre a v post eq sa hs => ?_
    have := h (.refBind r ts base :: pre) a v post (by rw [eq]; rfl) sa hs
    simpa only [List.append_assoc, List.singleton_append] using this
  | .access a v :: es, prior, [], _ => by simp [accessesHeldFrom]
  | .access a v :: es, prior, s :: ss, h => by
    simp only [accessesHeldFrom, Bool.and_eq_true]
    refine ⟨by simpa only [List.append_nil] using h [] a v es rfl s rfl,
      held_of es _ ss fun pre b w post eq sa hs => ?_⟩
    have := h (.access a v :: pre) b w post (by rw [eq]; rfl) sa (by
      simpa [RowEvent.accesses] using hs)
    simpa only [List.append_assoc, List.singleton_append] using this

omit [DecidableEq Ty] in
/-- `accessesMatch` from what it asks at each access. -/
theorem match_of {tc : TypeCells Ty} {dests : List Place} : ∀ (as : List Access) (ss : List (SAccess Ty))
    (before : Nat → Option Store), as.length = ss.length →
    (∀ i a s, as[i]? = some a → ss[i]? = some s →
      (before i).any (fun now => accessMatches tc val entry now act dests a s) = true) →
    accessesMatch tc val entry before act dests as ss = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, len, _ => by simp at len
  | _ :: _, [], _, len, _ => by simp at len
  | a :: as, s :: ss, before, len, h => by
    simp only [accessesMatch, Bool.and_eq_true]
    exact ⟨h 0 a s rfl rfl, match_of as ss _ (by simpa using len) fun i x y hx hy =>
      h (i + 1) x y (by simpa using hx) (by simpa using hy)⟩

omit [DecidableEq Ty] in
/-- `writesHeld` from what it asks at each write. -/
theorem writes_of {tc : TypeCells Ty} {before : Nat → Option Store} {accs : List Access} :
    ∀ (sas : List (SAccess Ty)) (n : Nat) (ws : List (Written Ty)),
    ws.length = (sas.filter fun a => a.kind == .write).length →
    (∀ i sa, sas[i]? = some sa → sa.kind = .write →
      ∃ w, writeEntryAt i sas ws = some w ∧ w.leaves tc (leftAt before accs (n + i)) = true) →
    writesHeld tc before accs n sas ws = true
  | [], _, ws, len, _ => by
    have : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst this
    rfl
  | x :: xs, n, ws, len, h => by
    rw [RowWrites.held_cons]
    cases isw : (x.kind == .write) with
    | true =>
      cases ws with
      | nil => simp [isw] at len
      | cons w ws =>
        simp only [↓reduceIte, Bool.and_eq_true]
        obtain ⟨w', at_, left⟩ := h 0 x rfl (beq_iff_eq.mp isw)
        have eq : w = w' := by simpa [writeEntryAt, isw] using at_
        subst eq
        refine ⟨by simpa using left, writes_of xs (n + 1) ws (by simpa [isw] using len) fun i sa hi hk => ?_⟩
        obtain ⟨w', at_, left⟩ := h (i + 1) sa (by simpa using hi) hk
        exact ⟨w', by simpa [writeEntryAt, isw] using at_, by rwa [show n + 1 + i = n + (i + 1) by omega]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine writes_of xs (n + 1) ws (by simpa [isw] using len) fun i sa hi hk => ?_
      obtain ⟨w', at_, left⟩ := h (i + 1) sa (by simpa using hi) hk
      exact ⟨w', by simpa [writeEntryAt, isw] using at_, by rwa [show n + 1 + i = n + (i + 1) by omega]⟩

end Pointwise

/-! ## Two families of snapshots that agree up to an index -/

section Snapshots
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {val : Valuation} {entry : Store} {act : ActId}
  {b1 b2 : Nat → Option Store} {N : Nat}

theorem argumentSources_agree {rt : Store → Root → Option Ty} {s : CaptureState Ty} :
    ∀ (args : List (Arg Ty)) (n : Nat) (tys : List Ty),
    (∀ i, i ≤ n + (args.flatMap (argAccesses (keyWidths val) c s.input)).length → b1 i = b2 i) →
      argumentSources c val entry rt act b1 s n tys args = argumentSources c val entry rt act b2 s n tys args
  | [], _, _, _ => by simp only [argumentSources]
  | .own l :: args, n, [], _ => by simp only [argumentSources]
  | .ref p :: args, n, [], _ => by simp only [argumentSources]
  | .own l :: args, n, t :: tys, h => by
    simp only [argumentSources]
    refine argumentSources_agree args _ tys fun i hi => h i ?_
    rw [List.flatMap_cons, List.length_append]
    simp only [argAccesses]
    omega
  | .ref p :: args, n, t :: tys, h => by
    simp only [argumentSources]
    rw [h n (by omega), argumentSources_agree args _ tys fun i hi => h i ?_]
    rw [List.flatMap_cons, List.length_append]
    simp only [argAccesses]
    omega

theorem captureEvent_agree {s : CaptureState Ty} {e : Ev Ty} (h : b1 s.accesses = b2 s.accesses) :
    captureEvent c val act b1 s e = captureEvent c val act b2 s e := by
  simp only [captureEvent, h]

theorem eventSources_agree {prog : OwnProgram Ty} {rt : Store → Root → Option Ty} {s : CaptureState Ty} {e : Ev Ty}
    (goes : e.endsStep = false)
    (le : s.accesses + (evAccesses (keyWidths val) c s.input s.index e).length ≤ N) (h : ∀ i, i ≤ N → b1 i = b2 i) :
    eventSources c prog val entry rt act b1 s e = eventSources c prog val entry rt act b2 s e := by
  have start := h s.accesses (by omega)
  cases e with
  | call f args ws dest again =>
    rw [show evAccesses (keyWidths val) c s.input s.index (.call f args ws dest again) =
      args.flatMap (argAccesses (keyWidths val) c s.input) from args_flat c s.input args] at le
    simp only [eventSources]
    exact argumentSources_agree args _ _ fun i hi => h i (by omega)
  | update => simp [Ev.endsStep] at goes
  | _ => simp only [eventSources, start]

/-- The formations of a row's first events are of their types' places, from
what holds of the events whose accesses are made (`rowSourcesTo`), and the
references they capture are the same in both families. -/
theorem sources_of {prog : OwnProgram Ty} {rt : Store → Root → Option Ty} {more : List (Ev Ty)} :
    ∀ (es : List (Ev Ty)) (s : CaptureState Ty), (∀ e ∈ es, e.endsStep = false) →
    (∀ i, i ≤ N → b1 i = b2 i) → s.accesses + (nodeAccessesFrom (keyWidths val) c s.index s.input es).length ≤ N →
    rowSourcesTo c prog val entry rt act b1 N s (es ++ more) = true →
      rowSources c prog val entry rt act b2 s es = true ∧
        es.foldl (captureEvent c val act b1) s = es.foldl (captureEvent c val act b2) s
  | [], _, _, _, _, _ => ⟨by simp only [rowSources], rfl⟩
  | e :: es, s, goes, h, le, src => by
    rw [nodeAccessesFrom, List.length_append] at le
    simp only [List.cons_append, rowSourcesTo] at src
    rw [ite_eq_right (by omega)] at src
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp src
    have cap := captureEvent_agree (c := c) (val := val) (act := act) (s := s) (e := e) (h s.accesses (by omega))
    obtain ⟨sources, fold⟩ := sources_of es (captureEvent c val act b1 s e)
      (fun x hx => goes x (List.mem_cons_of_mem _ hx)) h (by
      simp only [captureEvent]; omega) rest
    rw [cap] at sources
    simp only [rowSources, List.foldl_cons, Bool.and_eq_true]
    exact ⟨⟨(eventSources_agree (goes e List.mem_cons_self) (by omega) h).symm.trans one, sources⟩, by rw [fold, cap]⟩

omit [DecidableEq Ty] in
theorem foundAt_agree {accs : List Access} (h : ∀ i, i < accs.length → b1 i = b2 i) :
    foundAt b1 accs = foundAt b2 accs := by
  funext i
  simp only [foundAt]
  cases hi : accs[i]? with
  | none => rfl
  | some a => rw [h i (List.getElem?_eq_some_iff.mp hi).1]

theorem evWrites_agree {accs : List Access} (h : foundAt b1 accs = foundAt b2 accs) {st : AState Ty} {k n : Nat}
    {e : Ev Ty} :
    evWrites kw c st b1 accs k n e = evWrites kw c st b2 accs k n e := by
  have leaf : ∀ n l, leafValue kw c st b1 accs n l = leafValue kw c st b2 accs n l := by
    intro n l
    cases l <;> simp only [leafValue, h]
  have leaves : ∀ (ls : List (Leaf Ty)) n, leafValues kw c st b1 accs n ls = leafValues kw c st b2 accs n ls := by
    intro ls
    induction ls with
    | nil => intro n; rfl
    | cons l ls ih => intro n; simp only [leafValues, leaf, ih]
  cases e with
  | _ => simp only [evWrites, leaf, leaves, h]

/-- A row's first events leave what they write, and select the variants they
name, from what holds at each access that writes. -/
theorem matches_of {P : Type} {ctl : Control P} {accs : List Access} {more : List (Ev Ty)}
    (h : ∀ i, i ≤ accs.length → b1 i = b2 i) : ∀ (es : List (Ev Ty)) (k n : Nat) (st : AState Ty),
    (∀ e ∈ es, e.endsStep = false) → n + (nodeAccessesFrom kw c k st es).length ≤ accs.length →
    (∀ m sa, (nodeAccessesFrom kw c k st es)[m]? = some sa → sa.kind = .write →
      ∃ w, nodeWriteAt kw c b1 (accs.take (n + m)) k n st (es ++ more) m = some w ∧
        w.leaves c.tc (leftAt b2 accs (n + m)) = true) →
    variantsHeldTo kw c b1 accs k n st (es ++ more) = true →
      writesMatchSourcesFrom kw c b2 accs ctl k n st es = true
  | [], _, _, _, _, _, _, _ => by simp only [writesMatchSourcesFrom]
  | e :: es, k, n, st, all, len, point, var => by
    have goes := all e List.mem_cons_self
    rw [nodeAccessesFrom, List.length_append] at len
    simp only [List.cons_append, variantsHeldTo, Bool.and_eq_true] at var
    rw [writesMatchSourcesFrom.eq_def]
    dsimp only
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, matches_of h es (k + 1) _ _
      (fun x hx => all x (List.mem_cons_of_mem _ hx)) (by omega) (fun m sa hm hk => ?_) var.2⟩
    · cases e <;> first | rfl | simp [Ev.endsStep] at goes
    · have one := var.1
      cases e with
      | select l v bs cov =>
        have more_ : (leafAccesses kw c st l).length ≤ (evAccesses kw c st k (.select l v bs cov)).length := by
          simp only [evAccesses, List.length_append]
          omega
        simp only [show decide (accs.length < n + (leafAccesses kw c st l).length) = false by
          simp only [decide_eq_false_iff_not]; omega, Bool.false_or] at one
        cases l with
        | lit x => exact one
        | use p md =>
          have pos := leaf_pos kw c st p md
          simp only [variantHeld, leafValue, foundAt] at one ⊢
          rw [← h _ (by omega)]
          exact one
      | _ => rfl
    · refine writes_of _ n _ (RowWrites.evWrites_length c st b2 accs k n e) fun i sa hi hk => ?_
      have lt := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨w, at_, left⟩ := point i sa (by rw [nodeAccessesFrom, List.getElem?_append_left lt]; exact hi) hk
      refine ⟨w, ?_, left⟩
      rw [List.cons_append] at at_
      simp only [nodeWriteAt] at at_
      rw [ite_eq_left lt] at at_
      have full : evWrites kw c st b2 accs k n e = evWrites kw c st b2 (accs.take (n + i)) k n e := by
        have := evWrites_prefix (c := c) (st := st) (before := b2) (part := accs.take (n + i))
          (rest := accs.drop (n + i)) (k := k) (n := n) hi hk (by rw [List.length_take]; omega)
        rwa [List.take_append_drop] at this
      rw [full, ← evWrites_agree (foundAt_agree fun j hj => h j (by rw [List.length_take] at hj; omega))]
      exact at_
    · obtain ⟨w, at_, left⟩ := point ((evAccesses kw c st k e).length + m) sa (by
        rw [nodeAccessesFrom, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hm) hk
      rw [List.cons_append] at at_
      simp only [nodeWriteAt] at at_
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at at_
      rw [← Nat.add_assoc] at at_ left
      exact ⟨w, at_, left⟩

end Snapshots

end CutRow
end Kernel
