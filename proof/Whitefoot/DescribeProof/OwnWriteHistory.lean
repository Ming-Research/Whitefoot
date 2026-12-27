import Whitefoot.DescribeProof.Complete
import Whitefoot.DescribeProof.Expressions.HoldersKept
import Whitefoot.DescribeProof.Expressions.HolderReads
import Whitefoot.DescribeProof.Forms.Acts

/-!
# The history after a write or a consumption of a row (part L8, #2010)

The arrival after an act that changes the store counts as valid what the change
leaves valid of what the arrival before it did (`historyAfter`), and it has the
validity the records of the row leave (`ValidOn`). `history_chosen` gives a history
that answers both: at a root where the arrival's store holds a reference it says what
the first asks, and elsewhere what the trace after the row's records says.
`validOn_of_change` proves that the two agree where both speak. The row's store has
the references of the arrival's (`KeepsReferences`), and the trace records each of
those as the last bound at its root (`makes_recorded`).
-/

namespace Kernel
namespace DescribeProof.OwnWriteHistory

open OtherSteps FormsProof

theorem whole_root {p : Place} {r : Root} (path : p.path = []) (root : p.root = r) : p = ⟨r, []⟩ := by
  obtain ⟨_, _⟩ := p
  simp only at path root
  rw [path, root]

/-! ## The events of a change -/

/-- The event by which a change that leaves `h` at `p` ends references. -/
def changeEvent (p : Place) : Option Held → InvEv Place Root
  | some _ => .write p
  | none => .consume p

section Trace

variable {t : History} {s o : StrandId} {p : Place} {h : Option Held} {r : Root}

theorem last_quiet : ∀ (ks : List EvKind) (t : History), (∀ k ∈ ks, ∀ q ts b, k ≠ .refBind q ts b) →
    lastBind (Creation.appendEvents t s o ks) r = lastBind t r
  | [], t, _ => by rw [Creation.append_nil]
  | k :: ks, t, quiet => by
    rw [Creation.append_cons, last_quiet ks _ fun x hx => quiet x (List.mem_cons_of_mem _ hx)]
    exact last_unbinding fun q ts b => quiet k List.mem_cons_self q ts b

/-- The trace after a change: the access, and the reference it puts into a whole
root. -/
theorem change_trace : ∃ c : Access,
    invEvOf (fun _ => none) (⟨s, .access c, o, false⟩ : Event) = some (changeEvent p h) ∧
      ((Creation.appendEvents t s o ((changeRecords p h).map RowEvent.toEvKind) = t.push ⟨s, .access c, o, false⟩ ∧
          ∀ x, h = some x → x.targets.isNone = false → p.path ≠ []) ∨
        ∃ ts b, Creation.appendEvents t s o ((changeRecords p h).map RowEvent.toEvKind) =
          (t.push ⟨s, .access c, o, false⟩).push ⟨s, .refBind p.root ts b, o, false⟩ ∧ p.path = []) := by
  cases h with
  | none =>
    refine ⟨{ kind := .consume, place := p }, by simp [invEvOf, changeEvent], .inl ⟨?_, fun _ e => nomatch e⟩⟩
    simp only [changeRecords, List.map_cons, List.map_nil, RowEvent.toEvKind, Creation.append_cons, Creation.append_nil]
  | some v =>
    refine ⟨{ kind := .write, place := p }, by simp [invEvOf, changeEvent], ?_⟩
    unfold changeRecords RowEvent.ofWrite
    dsimp only
    split
    · rename_i ts at_ _
      refine .inr ⟨ts, v.support, ?_, at_⟩
      simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, Creation.append_cons, Creation.append_nil]
    · rename_i other
      refine .inl ⟨?_, fun x e refers whole => ?_⟩
      · simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, Creation.append_cons, Creation.append_nil]
      · cases e
        cases targets : v.targets with
        | none => simp [targets] at refers
        | some ts => exact other ts whole targets

/-- A change elsewhere binds nothing at the root. -/
theorem change_last (apart : p ≠ ⟨r, []⟩) :
    lastBind (Creation.appendEvents t s o ((changeRecords p h).map RowEvent.toEvKind)) r = lastBind t r := by
  obtain ⟨c, _, ⟨eq, _⟩ | ⟨ts, b, eq, whole⟩⟩ := change_trace (t := t) (s := s) (o := o) (p := p) (h := h)
  · rw [eq]
    exact last_unbinding fun _ _ _ e => nomatch e
  · have ne : p.root ≠ r := fun e => apart (whole_root whole e)
    rw [eq, Creation.last_push]
    show (if (p.root == r) = true then some (_, ts, b) else lastBind (t.push _) r) = _
    rw [ite_eq_right (by simpa using ne)]
    exact last_unbinding fun _ _ _ e => nomatch e

/-- A change elsewhere leaves a reference valid that was and that it does not end. -/
theorem change_valid (apart : p ≠ ⟨r, []⟩) {held : Held} {ts : List Place} (targets : held.targets = some ts) {i : Nat}
    (last : lastBind t r = some (i, ts, held.support)) :
    refValid (Creation.appendEvents t s o ((changeRecords p h).map RowEvent.toEvKind)) r =
      (refValid t r && !held.endedBy (changeEvent p h)) := by
  have one : ∀ c : Access, invEvOf (fun _ => none) (⟨s, .access c, o, false⟩ : Event) = some (changeEvent p h) →
      refValid (t.push ⟨s, .access c, o, false⟩) r = (refValid t r && !held.endedBy (changeEvent p h)) :=
    fun c kind => valid_after_change (fun _ => ⟨i, by rw [last, targets]; rfl⟩) kind (fun _ _ _ e => nomatch e)
      (by cases h <;> rfl)
  obtain ⟨c, kind, ⟨eq, _⟩ | ⟨us, b, eq, whole⟩⟩ := change_trace (t := t) (s := s) (o := o) (p := p) (h := h)
  · rw [eq]
    exact one c kind
  · have ne : p.root ≠ r := fun e => apart (whole_root whole e)
    rw [eq, valid_after_bind rfl ne]
    exact one c kind

/-- A reference put into a whole root is valid. -/
theorem change_here {x : Held} (value : h = some x) (refers : x.targets.isNone = false) (whole : p = ⟨r, []⟩) :
    refValid (Creation.appendEvents t s o ((changeRecords p h).map RowEvent.toEvKind)) r = true := by
  obtain ⟨c, _, ⟨_, no⟩ | ⟨us, b, eq, _⟩⟩ := change_trace (t := t) (s := s) (o := o) (p := p) (h := h)
  · exact absurd (congrArg Place.path whole) (no x value refers)
  · rw [eq, whole]
    exact refValid_push_bind _ _ rfl

end Trace

/-! ## The history -/

/-- A reference stands in a whole root. -/
theorem holds_whole {s : Store} {q : Place} {x : Held} (there : s.get? q = some x) (refers : x.targets.isNone = false) :
    q = ⟨q.root, []⟩ ∧ s.root? q.root = some x := by
  obtain ⟨r, path⟩ := q
  cases path with
  | nil => exact ⟨rfl, there⟩
  | cons i rest =>
    exfalso
    cases found : s.root? r with
    | none => simp [Store.get?, found] at there
    | some y =>
      cases y with
      | owned v =>
        have there : (v.at? (i :: rest)).map Held.owned = some x := by simpa [Store.get?, found] using there
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 there
        cases refers
      | _ => simp [Store.get?, found] at there

section History

variable {σ : StateSetting} {hist : Array Event → σ.History}

/-- What the history after a change of the store at `p` says of a root: what the
change leaves of the arrival's answer where its store holds a reference there, and
`rest` elsewhere. -/
def validThere (a : ArrivalAt σ) (p : Place) (h : Option Held) (rest : Root → Bool) (r : Root) : Bool :=
  if p = ⟨r, []⟩ then h.any (fun x => !x.targets.isNone) || rest r
  else match a.store.root? r with
    | some x => if x.targets.isNone then rest r else σ.refValid a.history r && !x.endedBy (changeEvent p h)
    | none => rest r

/-- At the saved entry bindings use the trace itself. No root of the state is
placed there, and the trace records a whole reference that was just bound. -/
theorem history_chosen (reads : ReadsTrace σ hist) (st : State σ) (a : ArrivalAt σ) (p : Place) (h : Option Held)
    (rest : Root → Bool) (more saved : List Root)
    (off : ∀ r ∈ more, r ∉ saved)
    (apart : ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → q.root ∉ saved)
    (bound : ∀ x : Held, h = some x → x.targets.isNone = false → p = ⟨p.root, []⟩ → rest p.root = true) :
    ∃ H : σ.History, (∀ b : ArrivalAt σ, b.history = H → historyAfter st a b p h (changeEvent p h) = true) ∧
      (∀ r ∈ more, σ.refValid H r = validThere a p h rest r) ∧
      ∀ r ∈ saved, σ.refValid H r = rest r := by
  let want := fun r => if r ∈ saved then rest r else validThere a p h rest r
  obtain ⟨t, valid⟩ := trace_of_valid want
    (p.root :: (more ++ saved) ++ st.roots.filterMap fun x => (a.place x.1).map (·.root))
  refine ⟨hist t, fun b eq => ?_, (fun r mem => ?_), fun r mem => ?_⟩
  rotate_left
  · rw [(reads t r).1, valid r (by simp [mem])]
    exact ite_eq_right (off r mem)
  · rw [(reads t r).1, valid r (by simp [mem])]
    exact ite_eq_left mem
  simp only [historyAfter, validAfter, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, eq]
  refine ⟨fun r mem q at_ => ?_, ?_⟩
  · by_cases same : q = p
    · exact .inl same
    refine .inr fun x there => ?_
    cases refers : x.targets.isNone with
    | true => exact .inl rfl
    | false =>
      refine .inr ?_
      obtain ⟨whole, root⟩ := holds_whole there refers
      have ne : p ≠ ⟨q.root, []⟩ := fun e => same (whole.trans e.symm)
      rw [(reads t q.root).1, valid q.root (List.mem_append_right _ (List.mem_filterMap.2 ⟨r, mem, by simp [at_]⟩))]
      have present : x.targets ≠ none := fun e => by rw [e] at refers; cases refers
      simp [want, apart r mem q at_, validThere, ne, root, present]
  · cases path : p.path.isEmpty with
    | false => exact .inl rfl
    | true =>
      refine .inr fun x value => ?_
      cases refers : x.targets.isNone with
      | true => exact .inl rfl
      | false =>
        refine .inr ?_
        have whole : p = ⟨p.root, []⟩ := whole_root (List.isEmpty_iff.mp path) rfl
        rw [(reads t p.root).1, valid p.root (by simp)]
        unfold want
        split
        · exact bound x value refers whole
        unfold validThere
        rw [ite_eq_left whole]
        rw [value, Option.any_some, refers]
        rfl

end History

/-! ## The validity the row's records leave -/

section Row

variable {P : Type} {m : Machine P} {s : StrandId} {σ : StateSetting}

/-- The records after others follow them in the trace. -/
theorem emit_more (recording : m.record = true) (xs ys : List RowEvent) :
    (m.emit s ((xs ++ ys).map RowEvent.toEvKind)).trace =
      Creation.appendEvents (m.emit s (xs.map RowEvent.toEvKind)).trace s (m.originOf s) (ys.map RowEvent.toEvKind) := by
  unfold Machine.emit
  rw [ite_eq_left recording, ite_eq_left recording, List.map_append]
  exact Creation.append_more _ _ _ _ _

/-- The history chosen has the validity the row's records leave, where its store has
the references of the arrival's and the trace records them. -/
theorem validOn_of_change (recording : m.record = true) {act : ActId} {acc : List RowEvent} {st st1 : State σ}
    {a b : ArrivalAt σ} {p : Place} {h : Option Held} {t : Store}
    (put : a.store.put p h = some b.store) (keeps : KeepsReferences st1 act t b.store)
    (recorded : ∀ r x ts, t.root? r = some x → x.targets = some ts → ∃ i,
      lastBind (m.emit s ((acc ++ changeRecords p h).map RowEvent.toEvKind)).trace r = some (i, ts, x.support))
    (older : ∀ r ∈ st1.roots, p ≠ ⟨.binding act r.1, []⟩ → ∃ u, (r.1, u) ∈ st.roots)
    (valid : ValidWith m s act acc st a)
    (saved : EntriesValidAs m s act (acc ++ changeRecords p h) st1 b)
    (chosen : ∀ r ∈ st1.roots, σ.refValid b.history (.binding act r.1) = validThere a p h
      (Kernel.refValid (m.emit s ((acc ++ changeRecords p h).map RowEvent.toEvKind)).trace) (.binding act r.1)) :
    ValidOn m s act acc (changeRecords p h) st a st1 b := by
  -- at each root the trace says no more than the history, and the same where the arrival had what the trace did
  have each : ∀ r ∈ st1.roots,
      (Kernel.refValid (m.emit s ((acc ++ changeRecords p h).map RowEvent.toEvKind)).trace (.binding act r.1) = true →
        σ.refValid b.history (.binding act r.1) = true) ∧
      (ValidAs m s act acc st a → σ.refValid b.history (.binding act r.1) =
        Kernel.refValid (m.emit s ((acc ++ changeRecords p h).map RowEvent.toEvKind)).trace (.binding act r.1)) := by
    intro r mem
    rw [chosen r mem]
    by_cases here : p = ⟨.binding act r.1, []⟩
    · unfold validThere
      rw [ite_eq_left here]
      cases put_ : h.any (fun x => !x.targets.isNone) with
      | false => simp
      | true =>
        obtain ⟨x, value, refers⟩ := (Option.any_eq_true ..).mp put_
        rw [emit_more recording, change_here value (by simpa using refers) here]
        simp
    · unfold validThere
      rw [ite_eq_right here]
      cases there : a.store.root? (.binding act r.1) with
      | none => simp
      | some x =>
        cases refers : x.targets.isNone with
        | true => simp [refers]
        | false =>
          simp only [refers, Bool.false_eq_true, ↓reduceIte]
          have after := (reference_apart put there refers).resolve_right here
          obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.mp (Option.isNone_eq_false_iff.mp refers)
          obtain ⟨i, last⟩ := recorded _ x ts (keeps r mem x after refers) targets
          rw [emit_more recording, change_last here] at last
          rw [emit_more recording, change_valid here targets last]
          obtain ⟨u, old⟩ := older r mem here
          refine ⟨fun both => ?_, fun as => ?_⟩
          rotate_left
          · have same : σ.refValid a.history (.binding act r.1) = _ := as (r.1, u) old
            rw [same]
          rw [Bool.and_eq_true] at both ⊢
          have kept : (!Kernel.refValid (m.emit s (acc.map RowEvent.toEvKind)).trace (.binding act r.1) ||
              σ.refValid a.history (.binding act r.1)) = true := List.all_eq_true.mp valid (r.1, u) old
          rw [Bool.or_eq_true, Bool.not_eq_true'] at kept
          refine ⟨kept.resolve_left fun ended => ?_, both.2⟩
          rw [both.1] at ended
          cases ended
  refine ⟨?_, (fun as r mem => (each r mem).2 as), fun _ => saved⟩
  unfold ValidWith keepsValid
  refine List.all_eq_true.mpr fun r mem => ?_
  rw [Bool.or_eq_true, Bool.not_eq_true']
  cases now : Kernel.refValid (m.emit s ((acc ++ changeRecords p h).map RowEvent.toEvKind)).trace (.binding act r.1) with
  | false => exact .inl rfl
  | true => exact .inr ((each r mem).1 now)

end Row

section Machine

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {acc : List RowEvent}
  {p : Place} {h : Option Held} {t : Store}

theorem recording (K : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand) : m.record = true :=
  ExitHistory.recording (row_runs K free reach ready found).1

/-- After the change the row makes, the last reference the trace records at a root
that holds one is the one it holds. -/
theorem makes_recorded (K : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand)
    (makes : RowMakes strand.reach (Code.rowAt (R.code src) f.point f.act) m.store acc p h t) :
    ∀ r x ts, t.root? r = some x → x.targets = some ts → ∃ i,
      lastBind (m.emit s ((acc ++ changeRecords p h).map RowEvent.toEvKind)).trace r = some (i, ts, x.support) := by
  intro r x ts there targets
  obtain ⟨good, run⟩ := row_runs K free reach ready found
  have record : m.record = true := ExitHistory.recording good
  have trace : ∀ es : List RowEvent, (m.emit s (es.map RowEvent.toEvKind)).trace =
      Creation.appendEvents m.trace s (m.originOf s) (es.map RowEvent.toEvKind) := by
    intro es
    unfold Machine.emit
    rw [ite_eq_left record]
    rfl
  rcases makes with ⟨row, u, c, next, path, move⟩ | ⟨⟨u, events, gone, rel, next, before, after, ran, owed, eq⟩, none_, over⟩
  · obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
    have path := RowPrefix.step path move
    have logged := ExitHistory.recordedCut good s path fun a v mem claim => by
      have made_ : a ∈ RowEvent.accesses (acc ++ changeRecords p h) := List.mem_filterMap.mpr ⟨_, mem, rfl⟩
      rw [CutRow.made_claimless
        (d := RowPart.ofPrefix good (K.ownership.attempts free) run point body atNode state path) made_] at claim
      cases claim
    obtain ⟨i, _, last, _⟩ := logged r x ts there targets
    rw [RowKept.trace_after _ record] at last
    exact ⟨i, by rw [trace]; exact last⟩
  · obtain ⟨events', ctl, ran'⟩ := over
    rw [ran] at ran'
    cases ran'
    subst eq
    subst none_
    have logged := ExitHistory.recordedAfter good run ran
    obtain ⟨i, _, last, _⟩ := logged r x ts there targets
    rw [RowKept.trace_after _ record] at last
    refine ⟨i, ?_⟩
    rw [trace, List.append_assoc, List.map_append, Creation.append_more, last_quiet]
    · exact last
    · intro k mem q us b e
      obtain ⟨ev, inside, rfl⟩ := List.mem_map.mp mem
      have owed_ : ev ∈ owedConsumes strand.reach [] rel ∨ ev = .access { kind := .consume, place := p } none := by
        rcases List.mem_append.mp inside with mem | mem
        · exact .inl (by rw [owed]; exact List.mem_append_left _ mem)
        · exact .inr (List.mem_singleton.mp (show ev ∈ [.access { kind := .consume, place := p } none] from mem))
      rcases owed_ with mem | rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        simp [RowEvent.toEvKind] at e
      · simp [RowEvent.toEvKind] at e

end Machine

end DescribeProof.OwnWriteHistory
end Kernel
