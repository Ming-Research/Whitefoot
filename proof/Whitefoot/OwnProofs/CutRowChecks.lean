import Whitefoot.OwnProofs.AttemptsRealized
import Whitefoot.OwnProofs.FirstAccess
import Whitefoot.OwnProofs.RowPart

/-!
# The comparisons of a row up to a cut, access by access (part L4)

A row that stopped is known by what `attemptRealizes` says at each access it
made. `RowRun` asks the same of the whole row up to the cut, as the checks on a
completed row do (`rowCompared`, `matchRefRecords`). The lemmas here put the
one form into the other. They speak of a node's events and of two families of
snapshots that agree up to an index `N`: the row's own, and those of the row
that stands for it up to the cut (`CutRow.lean`), which differs from it only
in what a self-tail call writes into its argument temporaries. So `Local` asks
that an event reads nothing past `N`: it lies before `N`, or it is a self-tail
call whose operands end there.
-/

namespace Kernel
namespace CutRow

open AttemptsRealized RowOwners

section Records

/-- The access at an index of a row's records, with the records around it. -/
theorem access_split : ∀ {es : List RowEvent} {i : Nat} {a : Access}, (RowEvent.accesses es)[i]? = some a →
    ∃ pre v post, es = pre ++ .access a v :: post ∧ (RowEvent.accesses pre).length = i
  | [], _, _, h => by simp [RowEvent.accesses] at h
  | .refBind r ts base :: es, i, a, h => by
    obtain ⟨pre, v, post, rfl, len⟩ := access_split (es := es) (i := i) h
    exact ⟨.refBind r ts base :: pre, v, post, rfl, len⟩
  | .access b w :: es, 0, a, h => by
    have eq : b = a := by simpa [RowEvent.accesses] using h
    subst eq
    exact ⟨[], w, es, rfl, rfl⟩
  | .access b w :: es, i + 1, a, h => by
    obtain ⟨pre, v, post, rfl, len⟩ := access_split (es := es) (i := i) (by simpa [RowEvent.accesses] using h)
    exact ⟨.access b w :: pre, v, post, rfl, by simp only [RowEvent.accesses] at len ⊢; simp [len]⟩

/-- The roots a row's records bind, in order. -/
def boundRoots (es : List RowEvent) : List Root :=
  es.filterMap fun
    | .refBind r _ _ => some r
    | .access .. => none

theorem boundRoots_append (xs ys : List RowEvent) : boundRoots (xs ++ ys) = boundRoots xs ++ boundRoots ys := by
  simp only [boundRoots, List.filterMap_append]

/-- Whether a record binds no argument temporary of activation `act`. -/
def notTemporary (act : ActId) : RowEvent → Bool
  | .refBind (.binding a x) _ _ => !(a == act && isArgName x)
  | _ => true

variable {Ty : Type} {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}

/-- The records of argument temporaries say nothing of the references a node
forms. -/
theorem follow_filter : ∀ (es : List RowEvent) (bs : List (RefCapture Ty)),
    (∀ b ∈ bs, isArgName b.name = false) → recordsFollow tc val st act bs es = true →
      recordsFollow tc val st act bs (es.filter (notTemporary act)) = true
  | [], _, _, _ => by simp [recordsFollow]
  | .access a v :: es, bs, names, h => by
    rw [List.filter_cons]
    simp only [notTemporary, ↓reduceIte]
    simp only [recordsFollow] at h ⊢
    exact follow_filter es bs names h
  | .refBind r ts base :: es, [], names, h => by
    rw [List.filter_cons]
    simp only [recordsFollow] at h
    split
    · simp only [recordsFollow]
      exact follow_filter es [] names h
    · exact follow_filter es [] names h
  | .refBind r ts base :: es, b :: bs, names, h => by
    rw [List.filter_cons]
    simp only [recordsFollow] at h
    by_cases here : (r == .binding act b.name) = true
    · have eq := beq_iff_eq.mp here
      subst eq
      have kept : notTemporary act (.refBind (.binding act b.name) ts base) = true := by
        simp [notTemporary, names b List.mem_cons_self]
      rw [here] at h
      simp only [↓reduceIte, Bool.and_eq_true] at h
      rw [kept]
      simp only [↓reduceIte, recordsFollow, here, Bool.and_eq_true]
      exact ⟨h.1, follow_filter es bs (fun x hx => names x (List.mem_cons_of_mem _ hx)) h.2⟩
    · rw [ite_eq_right here] at h
      have rest := follow_filter es (b :: bs) names h
      split
      · simp only [recordsFollow]
        rw [ite_eq_right here]
        exact rest
      · exact rest

/-- Records that bind the node's references in order are all accounted for by
them. -/
theorem match_of_follow {transfer : Root → List Place → RefSupport → Bool} : ∀ (es : List RowEvent)
    (bs more : List (RefCapture Ty)), boundRoots es = bs.map (fun b => Root.binding act b.name) →
      recordsFollow tc val st act (bs ++ more) es = true → matchRefRecords tc val st act transfer bs es = true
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
    cases kw : (x.kind == .write) with
    | true =>
      cases ws with
      | nil => simp [kw] at len
      | cons w ws =>
        simp only [↓reduceIte, Bool.and_eq_true]
        obtain ⟨w', at_, left⟩ := h 0 x rfl (beq_iff_eq.mp kw)
        have eq : w = w' := by simpa [writeEntryAt, kw] using at_
        subst eq
        refine ⟨by simpa using left, writes_of xs (n + 1) ws (by simpa [kw] using len) fun i sa hi hk => ?_⟩
        obtain ⟨w', at_, left⟩ := h (i + 1) sa (by simpa using hi) hk
        exact ⟨w', by simpa [writeEntryAt, kw] using at_, by rwa [show n + 1 + i = n + (i + 1) by omega]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine writes_of xs (n + 1) ws (by simpa [kw] using len) fun i sa hi hk => ?_
      obtain ⟨w', at_, left⟩ := h (i + 1) sa (by simpa using hi) hk
      exact ⟨w', by simpa [writeEntryAt, kw] using at_, by rwa [show n + 1 + i = n + (i + 1) by omega]⟩

end Pointwise

/-! ## Events that read nothing past an index -/

section Local
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty}

/-- The event `e` at index `k`, after `n` accesses, does not end its step and
reads nothing after the access `N`: it lies before it, or it is a self-tail
call and `N` is where its operands end. -/
def Local (c : Ctx Ty) (N k n : Nat) (st : AState Ty) (e : Ev Ty) : Prop :=
  e.endsStep = false ∧
    ((e.isTailCall = false ∧ n + (evAccesses c st k e).length ≤ N) ∨
      ∃ f args ws dest, e = .call f args ws dest true ∧ n + (args.flatMap (argAccesses c st)).length = N)

theorem Local.start {N k n : Nat} {st : AState Ty} {e : Ev Ty} (h : Local c N k n st e) : n ≤ N := by
  rcases h.2 with ⟨_, le⟩ | ⟨_, _, _, _, _, eq⟩ <;> omega

omit [DecidableEq Ty] in
theorem Local.plain {N k n : Nat} {st : AState Ty} {e : Ev Ty} [DecidableEq Ty] (h : Local c N k n st e) :
    e.isTransfer = false := by
  have goes := h.1
  cases e <;> first | rfl | simp [Ev.endsStep] at goes

/-- `Local` of each event of `es`. -/
def AllLocal (c : Ctx Ty) (N : Nat) : Nat → Nat → AState Ty → List (Ev Ty) → Prop
  | _, _, _, [] => True
  | k, n, st, e :: es =>
    Local c N k n st e ∧ AllLocal c N (k + 1) (n + (evAccesses c st k e).length) (evStep c st e).1 es

theorem AllLocal.at_ {N : Nat} : ∀ {pre : List (Ev Ty)} {k n : Nat} {st : AState Ty} {e : Ev Ty} {post : List (Ev Ty)},
    AllLocal c N k n st (pre ++ e :: post) →
      Local c N (k + pre.length) (n + (nodeAccessesFrom c k st pre).length)
        (pre.foldl (fun s e => (evStep c s e).1) st) e
  | [], _, _, _, _, _, h => h.1
  | x :: pre, k, n, st, e, post, h => by
    have := AllLocal.at_ (pre := pre) h.2
    rw [List.length_cons, nodeAccessesFrom, List.length_append, List.foldl_cons,
      show k + (pre.length + 1) = k + 1 + pre.length by omega, ← Nat.add_assoc]
    exact this

theorem call_accesses (st : AState Ty) (k f : Nat) (args : List (Arg Ty)) (ws : List (RPlace Ty)) (dest : Option String) :
    evAccesses c st k (.call f args ws dest true) = args.flatMap (argAccesses c st) ++
      (List.range args.length).map fun i => ⟨.write, [bindingLoc (tempName "arg" i)], false, none⟩ := by
  rw [← args_flat]
  rfl

/-- Events none of which ends its step read nothing after the accesses they
make, but for the writes of a self-tail call, which is the last of them. -/
theorem local_of : ∀ (es : List (Ev Ty)) (k n : Nat) (st : AState Ty), (∀ e ∈ es, e.endsStep = false) →
    tailCallEnds es = true → ∃ N, AllLocal c N k n st es ∧ N ≤ n + (nodeAccessesFrom c k st es).length ∧ n ≤ N ∧
      ∀ i sa, N ≤ n + i → (nodeAccessesFrom c k st es)[i]? = some sa →
        ∃ j, sa = ⟨.write, [bindingLoc (tempName "arg" j)], false, none⟩
  | [], _, n, _, _, _ => ⟨n, trivial, by simp [nodeAccessesFrom], Nat.le_refl _, by simp [nodeAccessesFrom]⟩
  | e :: es, k, n, st, goes, ends => by
    have here := goes e List.mem_cons_self
    cases tail : e.isTailCall with
    | false =>
      obtain ⟨N, all, le, ge, late⟩ := local_of es (k + 1) (n + (evAccesses c st k e).length) (evStep c st e).1
        (fun x hx => goes x (List.mem_cons_of_mem _ hx)) (FirstAccess.ends_rest ends tail)
      refine ⟨N, ⟨⟨here, .inl ⟨tail, ge⟩⟩, all⟩, by rw [nodeAccessesFrom, List.length_append]; omega, by omega, ?_⟩
      intro i sa hi at_
      rw [nodeAccessesFrom] at at_
      by_cases lt : i < (evAccesses c st k e).length
      · omega
      · rw [List.getElem?_append_right (by omega)] at at_
        exact late _ sa (by omega) at_
    | true =>
      have none_ : es = [] := by
        cases es with
        | nil => rfl
        | cons x es =>
          have exits := (RowTail.tail_split tail [] ends).2 x List.mem_cons_self
          have goesx := goes x (List.mem_cons_of_mem _ List.mem_cons_self)
          cases x <;> first
            | (simp [Ev.endsStep] at goesx; done)
            | cases exits
      subst none_
      cases e with
      | call f args ws dest again =>
        cases again with
        | false => cases tail
        | true =>
          refine ⟨n + (args.flatMap (argAccesses c st)).length,
            ⟨⟨here, .inr ⟨f, args, ws, dest, rfl, rfl⟩⟩, trivial⟩, ?_, by omega, ?_⟩
          · rw [nodeAccessesFrom, call_accesses]
            simp only [List.length_append]
            omega
          · intro i sa hi at_
            rw [nodeAccessesFrom, nodeAccessesFrom, List.append_nil, call_accesses,
              List.getElem?_append_right (by omega), List.getElem?_map] at at_
            obtain ⟨j, _, eq⟩ := Option.map_eq_some_iff.mp at_
            exact ⟨j, eq.symm⟩
      | _ => cases tail

end Local

/-! ## Two families of snapshots that agree up to an index -/

section Snapshots
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {val : Valuation} {entry : Store} {act : ActId}
  {b1 b2 : Nat → Option Store} {N : Nat}

theorem argumentSources_agree {rt : Store → Root → Option Ty} {s : CaptureState Ty} :
    ∀ (args : List (Arg Ty)) (n : Nat) (tys : List Ty),
    (∀ i, i ≤ n + (args.flatMap (argAccesses c s.input)).length → b1 i = b2 i) →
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
    (loc : Local c N s.index s.accesses s.input e) (h : ∀ i, i ≤ N → b1 i = b2 i) :
    eventSources c prog val entry rt act b1 s e = eventSources c prog val entry rt act b2 s e := by
  have start := h _ loc.start
  rcases loc.2 with ⟨tail, _⟩ | ⟨f, args, ws, dest, rfl, eq⟩
  · have goes := loc.1
    cases e with
    | call f args ws dest again => cases again <;> simp [Ev.endsStep, Ev.isTailCall] at goes tail
    | update => simp [Ev.endsStep] at goes
    | _ => simp only [eventSources, start]
  · simp only [eventSources]
    exact argumentSources_agree args _ _ fun i hi => h i (by omega)

/-- The formations of a row's first events are of their types' places, from
what holds of the events whose accesses are made (`rowSourcesTo`), and the
references they capture are the same in both families. -/
theorem sources_of {prog : OwnProgram Ty} {rt : Store → Root → Option Ty} {M : Nat} {more : List (Ev Ty)} :
    ∀ (es : List (Ev Ty)) (s : CaptureState Ty), AllLocal c N s.index s.accesses s.input es →
    (∀ i, i ≤ N → b1 i = b2 i) → s.accesses + (nodeAccessesFrom c s.index s.input es).length ≤ M →
    rowSourcesTo c prog val entry rt act b1 M s (es ++ more) = true →
      rowSources c prog val entry rt act b2 s es = true ∧
        es.foldl (captureEvent c val act b1) s = es.foldl (captureEvent c val act b2) s
  | [], _, _, _, _, _ => ⟨by simp only [rowSources], rfl⟩
  | e :: es, s, loc, h, le, src => by
    rw [nodeAccessesFrom, List.length_append] at le
    simp only [List.cons_append, rowSourcesTo] at src
    rw [ite_eq_right (by omega)] at src
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp src
    have cap := captureEvent_agree (c := c) (val := val) (act := act) (e := e) (h _ loc.1.start)
    obtain ⟨sources, fold⟩ := sources_of es (captureEvent c val act b1 s e) loc.2 h (by
      simp only [captureEvent]; omega) rest
    rw [cap] at sources
    simp only [rowSources, List.foldl_cons, Bool.and_eq_true]
    exact ⟨⟨(eventSources_agree loc.1 h).symm.trans one, sources⟩, by rw [fold, cap]⟩

omit [DecidableEq Ty] in
theorem foundAt_agree {accs : List Access} (h : ∀ i, i < accs.length → b1 i = b2 i) :
    foundAt b1 accs = foundAt b2 accs := by
  funext i
  simp only [foundAt]
  cases hi : accs[i]? with
  | none => rfl
  | some a => rw [h i (List.getElem?_eq_some_iff.mp hi).1]

theorem evWrites_agree {accs : List Access} (h : foundAt b1 accs = foundAt b2 accs) {st : AState Ty} {k n : Nat}
    {e : Ev Ty} (plain : e.isTransfer = false) :
    evWrites c st b1 accs k n e = evWrites c st b2 accs k n e := by
  have leaf : ∀ n l, leafValue c st b1 accs n l = leafValue c st b2 accs n l := by
    intro n l
    cases l <;> simp only [leafValue, h]
  have leaves : ∀ (ls : List (Leaf Ty)) n, leafValues c st b1 accs n ls = leafValues c st b2 accs n ls := by
    intro ls
    induction ls with
    | nil => intro n; rfl
    | cons l ls ih => intro n; simp only [leafValues, leaf, ih]
  have args : ∀ (as : List (Arg Ty)) n, argWrites c st b1 accs n as = argWrites c st b2 accs n as := by
    intro as
    induction as with
    | nil => intro n; rfl
    | cons a as ih => intro n; cases a <;> simp only [argWrites, leaf, ih]
  cases e with
  | transfer => cases plain
  | _ => simp only [evWrites, leaf, leaves, args, h]

/-- A row's first events leave what they write, and select the variants they
name, from what holds at each access that writes. -/
theorem matches_of {P : Type} {ctl : Control P} {accs : List Access} {more : List (Ev Ty)}
    (h : ∀ i, i ≤ N → b1 i = b2 i) (low : N ≤ accs.length) : ∀ (es : List (Ev Ty)) (k n : Nat) (st : AState Ty),
    AllLocal c N k n st es → n + (nodeAccessesFrom c k st es).length ≤ accs.length →
    (∀ m sa, (nodeAccessesFrom c k st es)[m]? = some sa → sa.kind = .write →
      ∃ w, nodeWriteAt c b1 (accs.take (n + m)) k n st (es ++ more) m = some w ∧
        w.leaves c.tc (leftAt b2 accs (n + m)) = true) →
    variantsHeldTo c b1 accs k n st (es ++ more) = true →
      writesMatchSourcesFrom c b2 accs ctl k n st es = true
  | [], _, _, _, _, _, _, _ => by simp only [writesMatchSourcesFrom]
  | e :: es, k, n, st, loc, len, point, var => by
    have plain := loc.1.plain
    have goes := loc.1.1
    rw [nodeAccessesFrom, List.length_append] at len
    simp only [List.cons_append, variantsHeldTo, Bool.and_eq_true] at var
    rw [writesMatchSourcesFrom.eq_def]
    dsimp only
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, matches_of h low es (k + 1) _ _ loc.2 (by omega) (fun m sa hm hk => ?_) var.2⟩
    · cases e <;> first | rfl | simp [Ev.endsStep] at goes
    · have one := var.1
      cases e with
      | select l v bs cov =>
        rcases loc.1.2 with ⟨_, le⟩ | ⟨_, _, _, _, eq, _⟩
        · have more_ : (leafAccesses c st l).length ≤ (evAccesses c st k (.select l v bs cov)).length := by
            simp only [evAccesses, List.length_append]
            omega
          simp only [show decide (accs.length < n + (leafAccesses c st l).length) = false by
            simp only [decide_eq_false_iff_not]; omega, Bool.false_or] at one
          cases l with
          | lit x => exact one
          | use p md =>
            have pos : 0 < (leafAccesses c st (.use p md)).length := by cases md <;> simp [leafAccesses]
            simp only [variantHeld, leafValue, foundAt] at one ⊢
            rw [← h _ (by omega)]
            exact one
        · cases eq
      | _ => rfl
    · refine writes_of _ n _ (RowWrites.evWrites_length c st b2 accs k n e) fun i sa hi hk => ?_
      have lt := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨w, at_, left⟩ := point i sa (by rw [nodeAccessesFrom, List.getElem?_append_left lt]; exact hi) hk
      refine ⟨w, ?_, left⟩
      rw [List.cons_append] at at_
      simp only [nodeWriteAt] at at_
      rw [ite_eq_left lt] at at_
      obtain ⟨q, sq, qi, hq, kq, le⟩ : ∃ q sq, q ≤ i ∧ (evAccesses c st k e)[q]? = some sq ∧ sq.kind = .write ∧
          n + q ≤ N := by
        rcases loc.1.2 with ⟨_, le⟩ | ⟨f, args, ws, dest, rfl, eq⟩
        · exact ⟨i, sa, Nat.le_refl _, hi, hk, by omega⟩
        · rw [call_accesses] at hi ⊢
          have ge := after_quiet (quiet_args args) hi hk
          rw [List.getElem?_append_right ge] at hi
          have inside := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_map, List.length_range] at inside
          refine ⟨_, ⟨.write, [bindingLoc (tempName "arg" 0)], false, none⟩, ge, ?_, rfl, by omega⟩
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_map,
            List.getElem?_range (by omega)]
          rfl
      have size : (accs.take (n + q)).length = n + q := by rw [List.length_take]; omega
      have full : evWrites c st b2 accs k n e = evWrites c st b2 (accs.take (n + q)) k n e := by
        have := evWrites_prefix (c := c) (st := st) (before := b2) (part := accs.take (n + q))
          (rest := accs.drop (n + q)) (k := k) (n := n) plain hq kq (by omega)
        rwa [List.take_append_drop] at this
      have part : evWrites c st b1 (accs.take (n + i)) k n e = evWrites c st b1 (accs.take (n + q)) k n e := by
        have := evWrites_prefix (c := c) (st := st) (before := b1) (part := accs.take (n + q))
          (rest := (accs.take (n + i)).drop (n + q)) (k := k) (n := n) plain hq kq (by omega)
        rw [← this]
        congr 1
        have cut : accs.take (n + q) = (accs.take (n + i)).take (n + q) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [cut, List.take_append_drop]
      rw [full, ← evWrites_agree (foundAt_agree fun j hj => h j (by omega)) plain, ← part]
      exact at_
    · obtain ⟨w, at_, left⟩ := point ((evAccesses c st k e).length + m) sa (by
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
