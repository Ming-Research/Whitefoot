module

public import Whitefoot.CallProof.MemberHandleMoves

/-! # The access or join by which a strand gains a handle [EXEC-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {v : StrandId} {l : MemberKey} {o : ObjId} {src : StepSource}

/-- An event in the row selected the shared handle through a mutable
holder, or through an object that a route keeps for the strand. The place it
read may be a proper ancestor of the holder. -/
theorem gain_read {kept : Machine SourcePt → StrandId → ObjId → Prop} (run : RunTo c env ms p) (lt : t < p)
    (step : stepAt c env (ms t) src = some (ms (t + 1)))
    (rows : RowsKeptBy kept c env (ms p))
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (holders : HoldersUnder ms j t v) (live : (ms t).liveAt o = true) (own : v <+: o.1)
    {e : Event} (mem : e ∈ stepEvents (ms t) (ms (t + 1)))
    (kind : e.kind = .share o ∨ e.kind = .atomicBegin o) :
    (∃ d ∈ stepEvents (ms t) (ms (t + 1)), ∃ q, d.kind = .access { kind := .read, place := q } ∧
      q.root.immutableB = false ∧ (∀ w, q.root ≠ .word w) ∧ ∃ b, q.covers b = true ∧ StoredBy ms j t v b) ∨
    (∃ i, kept (ms t) src.concerns i ∧ v <+: i.1) ∧ ActsAt ms t src.concerns ∧
      ∃ x, (ms t).strand? src.concerns = some x := by
  have reach := run.started (Nat.le_of_lt lt)
  obtain ⟨i, low, seen⟩ := HandleOrder.step_index mem
  have use : e.kind.usesObject o = true := by
    rcases kind with eq | eq <;> simp [eq, EvKind.usesObject, EvKind.objectUse]
  obtain ⟨s, z, before, rfl, look, here, prior, _⟩ := HandleOrder.origin reach step low seen use
  have taken : StepTaken c env (ms p) (ms t) z.id := by
    rw [StepWalk.found_id look]
    exact ⟨reach, _, step, run.reaches lt (Nat.le_refl _)⟩
  have localRows := rows.1 (ms t) z
  have acts : ActsAt ms t s := ⟨i, e, ⟨low, seen⟩,
    (HandleOrder.own_use step low seen (HandlePlaces.use_of_object use)).1, HandlePlaces.use_of_object use⟩
  have same : z.id = s := Lineage.foundId look
  have reads {f : Frame SourcePt} {accs : List Access} {words : List Place}
      (all : ∀ b ∈ accs, .access b ∈ before)
      (sources : HandleSources (kept (ms t) z.id) (ms t) z f accs words)
      (sel : SelectsHandle (kept (ms t) z.id) (ms t).store z f (ReadIn accs) o) :
      (∃ d ∈ stepEvents (ms t) (ms (t + 1)), ∃ q, d.kind = .access { kind := .read, place := q } ∧
        q.root.immutableB = false ∧ (∀ w, q.root ≠ .word w) ∧ ∃ b, q.covers b = true ∧ StoredBy ms j t v b) ∨
      (∃ i, kept (ms t) s i ∧ v <+: i.1) ∧ ActsAt ms t s ∧ ∃ x, (ms t).strand? s = some x := by
    rcases selection_source history V free
      (fun w under alive b held => holders w under alive (.place b) held)
      sel (HandleOrder.links_of sources) live own with ⟨q, read, rest⟩ | ⟨w, here, below⟩
    case inr => exact .inr ⟨⟨w, by rw [← same]; exact here, below⟩, acts, z, look⟩
    obtain ⟨_, d, first, _, hd, kd⟩ := prior _ (all _ read)
    exact .inl ⟨d, StrandTrace.mem_events first hd, q, kd, rest⟩
  have from_ := here.src
  have hz := List.mem_of_find?_eq_some look
  rcases kind with eq | eq <;> rw [eq] at from_ use
  · cases from_ with
    | idle h => rw [h o] at use; cases use
    | share ran _ all =>
      have facts := localRows _ _ _ _ _ taken hz ran.mode ran.owes ran.frames ran.row
      exact reads all facts.1 facts.2
  · cases from_ with
    | idle h => rw [h o] at use; cases use
    | begin ran named all =>
      have facts := localRows _ _ _ _ _ taken hz ran.mode ran.owes ran.frames ran.row
      exact reads all facts.1 (facts.2 _ named).1

/-- Taking a result or retiring a binding is a join. A statement
holder, on the other hand, can only be taken by its own strand. -/
theorem GainsHandle.source {kept : Machine SourcePt → StrandId → ObjId → Prop} (gain : GainsHandle (ms t) (ms (t + 1)) src o)
    (jt : j < t) (counted : ∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m)
    (run : RunTo c env ms p) (lt : t < p)
    (step : stepAt c env (ms t) src = some (ms (t + 1)))
    (rows : RowsStayLocalIn c env (ms p)) (borrowed : RowsKeptBy kept c env (ms p))
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (holders : HoldersUnder ms j t v) (live : (ms t).liveAt o = true) (own : v <+: o.1) :
    v <+: src.concerns ∨
    (∃ e ∈ stepEvents (ms t) (ms (t + 1)), ∃ s, e.kind = .join s ∧
      (v <+: s ∨ ∃ (q : Place) (name : String), q.root = .binding (s, 0) name ∧ StoredBy ms j t v q)) ∨
    (∃ e ∈ stepEvents (ms t) (ms (t + 1)), ∃ (a : Access), e.kind = .access a ∧
      (a.writes = true ∨ a.place.root.immutableB = false) ∧
      (∀ w, a.place.root ≠ .word w) ∧ ∃ q, a.place.covers q = true ∧ StoredBy ms j t v q) ∨
    (∃ i, kept (ms t) src.concerns i ∧ v <+: i.1) ∧ ActsAt ms t src.concerns ∧
      ∃ x, (ms t).strand? src.concerns = some x := by
  rcases gain with ⟨h, held, takes⟩ | ⟨e, he, kind⟩
  · have old := holders o own live h held
    cases h with
    | place q =>
      simp only [Machine.takes, Bool.or_eq_true] at takes
      rcases takes with write | join
      · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp write
        cases eq : e.kind with
        | access a =>
          simp only [eq, Bool.and_eq_true] at ok
          have plain := V.no_word_holder run rows counted jt lt own live held
          rw [(ov_covers_iff.mp ok.2).1] at plain
          exact .inr (.inr (.inl ⟨e, he, a, eq, .inl ok.1, plain, q, ok.2, old⟩))
        | _ => simp [eq] at ok
      · split at join
        · rename_i s u name root
          simp only [Bool.and_eq_true, beq_iff_eq] at join
          obtain ⟨rfl, events⟩ := join
          obtain ⟨e, he, kind⟩ := List.any_eq_true.mp events
          exact .inr (.inl ⟨e, he, s, by simpa using kind, .inr ⟨q, name, root, old⟩⟩)
        · cases join
    | result s =>
      simp only [Machine.takes] at takes
      obtain ⟨e, he, kind⟩ := List.any_eq_true.mp takes
      exact .inr (.inl ⟨e, he, s, by simpa using kind, .inl old⟩)
    | statement s =>
      simp only [Machine.takes, Bool.and_eq_true, beq_iff_eq] at takes
      rw [← takes.1]
      exact .inl old
    | status => cases old
  · rcases gain_read run lt step borrowed history V free holders live own he kind with
      ⟨d, hd, q, eq, changeable, rest⟩ | keeps
    · exact .inr (.inr (.inl ⟨d, hd, _, eq, .inr changeable, rest⟩))
    · exact .inr (.inr (.inr keeps))

#print axioms GainsHandle.source

end Kernel.CallProof
