module

public import Whitefoot.DescribeProof.Forms.AtomicParameters
public import Whitefoot.DescribeProof.Forms.ParameterStates
public import Whitefoot.DescribeProof.Forms.WaitingEdge

/-!
# The reads of the handles at a waiting frame (part L8, #2123)

Each walk uses the inputs of the original row. Its read events leave
reference validity unchanged at the guard machine, and its symbolic
read preserves the roots to which validity applies, so the next walk
starts as the first did.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof StateProof StateProof.Extend StateProof.Growing

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f : Frame SourcePt}
  {made m : Machine SourcePt} {earlier prior : List (Machine SourcePt)}
  {strand st : Strand SourcePt} {fn : SourceFn} {tree : Tree} {state : State (R.setting src)}
  {original inputs : SValuation → Prop} {callers : List (Frame SourcePt)}
  {o : ObjId} {hd : Atomic} {next : SourcePt}

private theorem valid_after_handle {σ : StateSetting} {act : ActId}
    {before after : State σ} {a b : ArrivalAt σ} {events : List RowEvent} {p : Place}
    (quiet : ∀ e ∈ events, e.IsRead)
    (left : ValidOn m s act [] (events ++ [.access {kind := .read, place := p} none]) before a after b)
    (valid : ValidAs m s act [] before a) : ValidAs m s act [] after b := by
  have reads : ∀ e ∈ events ++ [RowEvent.access {kind := .read, place := p} none], e.IsRead := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact quiet e h
    · rw [List.mem_singleton.mp h]
      rfl
  exact (validAs_reads (acc := []) reads).mp (left.2.1 valid)

set_option maxHeartbeats 1000000 in
/-- The acts that read the handles still to come are taken one handle after
another, each from an arrival with the machine's store. -/
private theorem reads_taken (h : DescribePremises w permits src env start received)
    (expressions : ExpressionsTake R src env start m prior)
    (H : Here R src made earlier s f strand fn tree state original)
    (live : m.ended = none) {seen : List (Held × Nat)}
    (found : m.strand? s = some st) (idle : st.pending = [])
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    (kind : tree.stmt.prod = "atomic_stmt")
    (each : ∀ z ∈ atomicTargets tree.stmt, ∃ i events place, (∀ e ∈ events, e.IsRead) ∧
      Walks (Q := SourcePt) st.reach m.store
        (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
          (tree.stmt.tokens.length * 4 + 8) z.2) (.gives m.store events place) ∧
        st.reach.redirect = [] ∧
        ({kind := .read, place := place.place} : Access).defined m.store st.reach.holding = true ∧ m.store.get? place.place = some (.owned (.handle i)))
    {tag : Nat → String → String} (ts : List (String × Tree)) (n : Nat)
    {walks done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (inside : ∀ z ∈ ts, z ∈ atomicTargets tree.stmt)
    {inner : List (String × String)}
    (read : handleReads inner (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (tree.stmt.tokens.length * 4 + 8) tag ((ts.map (·.2)).zipIdx n) = some walks)
    (along : Along R src m prior s f state inputs done a held) (store : a.store = m.store)
    (valid : ValidAs m s f.readAct [] (state.applyAll done) a) (edge : OnEdge R src f state (done ++ walks)) :
    ∃ b out, Along R src m prior s f state inputs (done ++ walks) b out ∧ b.store = m.store ∧
      ValidAs m s f.readAct [] (state.applyAll (done ++ walks)) b := by
  induction ts generalizing n walks done a held with
  | nil =>
    have read : some [] = some walks := read
    cases read
    rw [List.append_nil]
    exact ⟨a, held, along, store, valid⟩
  | cons z ts ih =>
    have read : handleReads inner (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (tree.stmt.tokens.length * 4 + 8) tag ((z.2, n) :: (ts.map (·.2)).zipIdx (n + 1)) = some walks := read
    rw [handleReads] at read
    obtain ⟨⟨acts, q⟩, gives, read⟩ := Option.bind_eq_some_iff.1 read
    dsimp only at read
    split at read
    · obtain ⟨act, reading, read⟩ := Option.bind_eq_some_iff.1 read
      obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.1 read
      obtain rfl := Option.some.inj eq
      have split : done ++ (acts ++ act :: tail) =
          done ++ (acts ++ [act]) ++ tail := by simp
      rw [split] at edge ⊢
      have mem := inside z List.mem_cons_self
      obtain ⟨sighted, place_⟩ := KnownReferents.handle_seen h.reads H.mem H.stands kind (List.mem_map_of_mem mem)
      obtain ⟨i, events, place, quiet, walk, plain, defined, got⟩ := each z mem
      have full := lookup_walk (i := i) walk (by rw [plain]; exact defined) (by rw [plain]; exact got)
      rw [← store] at full
      obtain ⟨b, out, taken, same, left⟩ := expressions.handleValue s f st found fn H.fn_ tree.stmt
        (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
        (tree.stmt.tokens.length * 4 + 8) (by rw [rowReads, H.stands]; exact List.mem_cons_self) rfl
        z.2 place_ (sighted.place place_) _ _ _ gives _ reading _ _ _ []
        (along.inRow valid.validWith edge.before)
        (.inr ⟨rfl, live, idle, callers, o, hd, seen, next, z.1, mode, frames, mem⟩) _ _ _ full
      have rootless := Formed.rootless_append (Formed.place_rootless gives)
        (Formed.rootless_cons (Formed.reading_rootless _ _ _ reading) Formed.rootless_nil)
      refine ih (n + 1) (fun t there => inside t (List.mem_cons_of_mem _ there)) rest
        (along.step taken (places_stay taken rootless)) (same.trans store) ?_ edge
      rw [State.applyAll_append]
      exact valid_after_handle quiet left valid
    · cases read

/-- The reads of all the handles. -/
theorem waiting_read (h : DescribePremises w permits src env start received)
    (expressions : ExpressionsTake R src env start m prior)
    (H : Here R src made earlier s f strand fn tree state original)
    (live : m.ended = none) {seen : List (Held × Nat)}
    (found : m.strand? s = some st) (idle : st.pending = [])
    (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    (kind : tree.stmt.prod = "atomic_stmt")
    (each : ∀ z ∈ atomicTargets tree.stmt, ∃ i events place, (∀ e ∈ events, e.IsRead) ∧
      Walks (Q := SourcePt) st.reach m.store
        (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
          (tree.stmt.tokens.length * 4 + 8) z.2) (.gives m.store events place) ∧
        st.reach.redirect = [] ∧
        ({kind := .read, place := place.place} : Access).defined m.store st.reach.holding = true ∧ m.store.get? place.place = some (.owned (.handle i)))
    {tag : Nat → String → String} {walks : List (Act (R.setting src))}
    {inner : List (String × String)}
    (read : handleReads inner (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (tree.stmt.tokens.length * 4 + 8) tag ((atomicTargets tree.stmt).map (·.2)).zipIdx = some walks)
    (along : Along R src m prior s f state inputs [] (R.reading src m prior s f) inputs)
    (edge : OnEdge R src f state walks) :
    Formed.OperandActs walks ∧ ∃ a out, Along R src m prior s f state inputs walks a out ∧ a.store = m.store ∧
      (state.applyAll walks).formalsRooted = true ∧ ValidAs m s f.readAct [] (state.applyAll walks) a := by
  have eaten := DescribeProof.RootTypes.reads_operands _ read
  obtain ⟨after, transfer⟩ := id edge
  have all := H.formed _ transfer
  rw [actsFormed_append, Bool.and_eq_true] at all
  have initial := wellFormed_iff.1 H.wellFormed
  have params := ParameterRoots.at_point h.accepts h.reads h.laws H.state H.mem
    (DescribeProof.KnownReferents.of_fn H.named H.caller)
  have before := (Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := state)
    (strand := st) h.validity).valid
  obtain ⟨a, out, reached, store, valid⟩ := reads_taken h expressions H live found idle mode frames kind each
    (atomicTargets tree.stmt) 0 (fun _ mem => mem) read along rfl before edge
  exact ⟨eaten, a, out, reached, store, operands_rooted h.laws initial all.1 eaten (params.rooted initial), valid⟩

end Kernel.FormsProof
