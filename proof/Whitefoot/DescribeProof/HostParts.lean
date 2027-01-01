module

public import Whitefoot.DescribeProof.Forms.ReferencesHome
public import Whitefoot.ConcurrencyProof.JoinStorage
public import Whitefoot.DescribeProof.HostWriteBack
public import Whitefoot.DescribeProof.HostPassed
public import Whitefoot.DescribeProof.WaysKept.HostLayout
public import Whitefoot.DescribeProof.Returns.Typed

/-! # Typed replacement along a possibly short host answer -/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open SerialMemberCalls (Puts)

variable {σ : StateSetting} {a b : Store}

/-- Each paired answer is owned. Unpaired targets and excess values
do not run a put, so neither can supply a fresh reference. -/
theorem reference_before_answer {p : Place} {ref : Held} :
    ∀ (targets : List (Place × σ.Ty)) (values : List Held) {a : Store}, hostWritesFit σ targets values = true →
      (hostWritten a ((targets.map Prod.fst).zip values)).get? p = some ref →
      ref.targets.isNone = false → a.get? p = some ref
  | [], _, _, _, found, _ => found
  | _ :: _, [], _, _, found, _ => found
  | (q, ty) :: rest, v :: vs, a, fit, found, isRef => by
    simp only [hostWritesFit, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fit
    have before := reference_before_answer (a := (a.put q (some v)).getD a) rest vs fit.2 found isRef
    cases put : a.put q (some v) with
    | none => simpa only [put, Option.getD_none] using before
    | some b =>
      rw [put, Option.getD_some] at before
      refine FormsProof.put_no_reference put ?_ before isRef
      intro x eq
      rw [← Option.some.inj eq]
      have typed := fit.1
      cases v with
      | owned => rfl
      | _ => cases typed

/-- The value at one listed place either comes from the response at
that position or survives from the original store. -/
private theorem answer_at {p : Place} {ty : σ.Ty} :
    ∀ (targets : List (Place × σ.Ty)) (values : List Held),
      (p, ty) ∈ targets → hostWritesFit σ targets values = true →
      (∀ z ∈ (targets.map Prod.fst).zip values, b.get? z.1 = some z.2) →
      (∀ q ∈ (targets.map Prod.fst).drop values.length, b.get? q = a.get? q) →
      (∃ v, b.get? p = some (.owned v) ∧ σ.typed v ty = true) ∨ b.get? p = a.get? p
  | [], _, mem, _, _, _ => by cases mem
  | x :: xs, [], mem, _, _, suffix =>
    .inr (suffix p (List.mem_map.mpr ⟨_, mem, rfl⟩))
  | x :: xs, y :: ys, mem, fit, reads, suffix => by
    obtain ⟨q, t⟩ := x
    simp only [hostWritesFit, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fit
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      obtain ⟨first, _⟩ := fit
      cases y with
      | owned v =>
        exact .inl ⟨v, reads (p, .owned v) List.mem_cons_self, (Bool.and_eq_true_iff.mp first).2⟩
      | _ => cases first
    · exact answer_at xs ys later fit.2 (fun z hz => reads z (List.mem_cons_of_mem _ hz)) suffix

/-- Only the paired values, untouched suffix and shapes above
targets are needed in the caller's store. -/
structure AnswerReads (a b : Store) (writes : List Place) (values : List Held) : Prop where
  paired : ∀ z ∈ writes.zip values, b.get? z.1 = some z.2
  suffix : ∀ p ∈ writes.drop values.length, b.get? p = a.get? p
  shape : ∀ q, (∀ p ∈ writes, p.covers q = false) → Returns.SameShape a b q

theorem AnswerReads.of_puts {writes : List Place} {values : List Held}
    (apart : writes.Pairwise (fun x y => x.overlaps y = false)) (puts : Puts a (writes.zip values) b) :
    AnswerReads a b writes values := by
  obtain ⟨reads, suffix⟩ := puts_readback _ _ puts apart
  refine ⟨reads, suffix, fun q off => ((prefix_frames _ puts).2 q ?_).symm⟩
  exact fun x hx => Bool.eq_false_iff.mp (off x.1 (List.of_mem_zip hx).1)

/-- Production can start in a different store, in particular after
a wait. Only the listed targets need agree with the argument store.
The replay supplies its own evidence for ancestors. -/
theorem AnswerReads.of_replay {a1 a2 : ArrivalAt σ} {before finish : Store}
    {ws : List (String × Place)} {writes : List Place} {values : List Held}
    (apart : writes.Pairwise (fun x y => x.overlaps y = false))
    (puts : Puts before (writes.zip values) finish)
    (same : ∀ p ∈ writes, before.get? p = a1.store.get? p)
    (order : ws.map Prod.snd = writes) (taken : ReplayedWrites ws a1 a2 finish) :
    AnswerReads a1.store a2.store writes values := by
  have read : ∀ p ∈ writes, a2.store.get? p = finish.get? p := by
    intro p mem
    rw [← order] at mem
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    exact taken.taken w hw
  obtain ⟨paired, suffix⟩ := puts_readback _ _ puts apart
  refine ⟨fun z hz => (read z.1 (List.of_mem_zip hz).1).trans (paired z hz), ?_, ?_⟩
  · intro p hp
    have mem := List.mem_of_mem_drop hp
    exact (read p mem).trans ((suffix p hp).trans (same p mem))
  · intro q off
    apply Returns.quiet_shape (Returns.changed_at_return taken.outside taken.around)
    intro w hw
    exact off w.2 (by rw [← order]; exact List.mem_map_of_mem hw)

/-- Both immediate and waiting outcomes give the same readback
on a replay, without equating the two starting stores. -/
theorem AnswerReads.of_host {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {s : StrandId} {act : ActId} {made last : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt} {v : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (ok : HostWrote (now :: prior) s made earlier g strand store events fn args waits dest writes next v values last)
    {a1 a2 : ArrivalAt (R.setting src)} {ws : List (String × Place)}
    (agree : ∀ p ∈ writes, store.get? p = a1.store.get? p)
    (order : ws.map Prod.snd = writes) (taken : ReplayedWrites ws a1 a2 last.store) :
    AnswerReads a1.store a2.store writes values := by
  obtain ⟨before, same, wrote, _⟩ := WaysKept.host_produced h free ex within row ok
  have sub := (List.suffix_cons now prior).trans within
  have apart := WaysKept.host_apart h free
    (newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))) row
  rw [WaysKept.host_reached h free ex sub row] at wrote
  exact AnswerReads.of_replay apart wrote.puts (fun p hp => (same p hp).trans (agree p hp)) order taken

/-- The parent comparison covers the whole physical path, including
parents outside the parameter's version. No other target can cover
such a parent because it would cover the parameter itself. -/
theorem AnswerReads.written_part {targets : List (Place × σ.Ty)} {values : List Held} {p : Place} {ty : σ.Ty}
    (fit : hostWritesFit σ targets values = true)
    (apart : (targets.map Prod.fst).Pairwise (fun x y => x.overlaps y = false))
    (answer : AnswerReads a b (targets.map Prod.fst) values)
    (mem : (p, ty) ∈ targets)
    (old : ∃ v, a.get? p = some (.owned v) ∧ σ.typed v ty = true) :
    Returns.Part (σ := σ) a b (p, ty) := by
  obtain ⟨v, found, typed⟩ := old
  refine ⟨⟨v, found⟩, ?_, ?_⟩
  · rcases answer_at _ _ mem fit answer.paired answer.suffix with answer | kept
    · exact answer
    · exact ⟨v, kept.trans found, typed⟩
  · intro q above strict
    apply answer.shape
    intro x hx
    apply Bool.eq_false_iff.mpr
    intro hit
    have over : x.covers p = true := ov_covers_trans hit above
    have member : p ∈ targets.map Prod.fst := List.mem_map.mpr ⟨_, mem, rfl⟩
    rcases JoinStorage.pairwise_mem _ apart x p hx member with eq | left | right
    · rw [eq] at hit
      exact Bool.false_ne_true (strict.symm.trans hit)
    · simp [Place.overlaps, over] at left
    · simp [Place.overlaps, over] at right

theorem written_part {targets : List (Place × σ.Ty)} {values : List Held} {p : Place} {ty : σ.Ty}
    (fit : hostWritesFit σ targets values = true)
    (apart : (targets.map Prod.fst).Pairwise (fun x y => x.overlaps y = false))
    (puts : Puts a ((targets.map Prod.fst).zip values) b)
    (mem : (p, ty) ∈ targets)
    (old : ∃ v, a.get? p = some (.owned v) ∧ σ.typed v ty = true) :
    Returns.Part (σ := σ) a b (p, ty) := by
  exact AnswerReads.written_part fit apart (AnswerReads.of_puts apart puts) mem old

/-- Recover the target type from the same occurrence of the parameter,
including the element type for a projected range. -/
theorem typed_group {params : List (RootEntry σ.toRelSetting)} {names : List String}
    {targets : List (Place × σ.Ty)} {e : RootEntry σ.toRelSetting} {ty : σ.Ty}
    (lookup : hostTargets? σ params names = some targets)
    (listed : e.name ∈ names) (found : params.find? (·.name == e.name) = some e)
    (refers : σ.referent e.ty = some ty) :
    ∀ x ∈ e.held.typedPlaces ty, x ∈ targets := by
  rw [targets_groups] at lookup
  obtain ⟨groups, mapped, eq⟩ := Option.bind_eq_some_iff.mp lookup
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp listed
  obtain ⟨group, made, index⟩ := FormsProof.mapM_get _ _ mapped i _ at_
  have same : group = e.held.typedPlaces ty := by
    cases held : e.held with
    | owned => simp [group?, found, refers, held] at made
    | ref p ks =>
      simp [group?, found, refers, held] at made
      simpa [Held.typedPlaces] using made.symm
    | range base es ks =>
      cases elem : σ.element ty with
      | none => simp [group?, found, refers, held, elem] at made
      | some el =>
        simp [group?, found, refers, held, elem] at made
        simpa [Held.typedPlaces, elem] using made.symm
  intro x hx
  rw [← Option.some.inj eq]
  exact List.mem_flatten.mpr ⟨group, List.mem_of_getElem? index, by rw [same]; exact hx⟩

theorem AnswerReads.parameter_parts {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ}
    {args : List Owned} {writes : List Place} {targets : List (Place × σ.Ty)}
    {e : RootEntry σ.toRelSetting} {ty : σ.Ty} {region : RowRegion} {values : List Held}
    (passed : HostPassed σ sig args writes params targets)
    (listed : (e.name, region) ∈ σ.rowWrites sig.fn)
    (found : params.find? (·.name == e.name) = some e) (refers : σ.referent e.ty = some ty)
    (there : ReferentThere σ a ty e.held) (fit : hostWritesFit σ targets values = true)
    (apart : writes.Pairwise (fun x y => x.overlaps y = false)) (answer : AnswerReads a b writes values) :
    ∀ y ∈ e.held.typedPlaces ty, Returns.Part (σ := σ) a b y := by
  obtain ⟨_, _, _, lookup, order⟩ := passed
  subst writes
  intro y hy
  have mem := typed_group lookup (List.mem_map.mpr ⟨_, listed, rfl⟩) found refers y hy
  exact AnswerReads.written_part fit apart answer mem ((Returns.named_typed there).2 y hy).2

theorem parameter_parts {params : List (RootEntry σ.toRelSetting)} {sig : EntrySig σ}
    {args : List Owned} {writes : List Place} {targets : List (Place × σ.Ty)}
    {e : RootEntry σ.toRelSetting} {ty : σ.Ty} {region : RowRegion} {values : List Held}
    (passed : HostPassed σ sig args writes params targets)
    (listed : (e.name, region) ∈ σ.rowWrites sig.fn)
    (found : params.find? (·.name == e.name) = some e) (refers : σ.referent e.ty = some ty)
    (there : ReferentThere σ a ty e.held) (fit : hostWritesFit σ targets values = true)
    (apart : writes.Pairwise (fun x y => x.overlaps y = false)) (puts : Puts a (writes.zip values) b) :
    ∀ y ∈ e.held.typedPlaces ty, Returns.Part (σ := σ) a b y := by
  exact AnswerReads.parameter_parts passed listed found refers there fit apart (AnswerReads.of_puts apart puts)

end Kernel.DescribeProof.HostCalls
