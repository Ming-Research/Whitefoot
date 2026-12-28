import Whitefoot.DescribeProof.Forms.AtomicParameters
import Whitefoot.DescribeProof.Forms.ParameterStates
import Whitefoot.DescribeProof.Forms.WaitingEdge

/-!
# The reads of the handles at a waiting frame (part L8, #2123)

Each walk uses the inputs of the original row. Its read events leave
reference validity unchanged at the guard machine, and its symbolic
read preserves the roots to which validity applies, so the next walk
starts as the first did.
-/

namespace Kernel.FormsProof

open DescribeProof StateProof StateProof.Extend StateProof.Growing

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f : Frame SourcePt}
  {made m : Machine SourcePt} {earlier prior : List (Machine SourcePt)}
  {strand st : Strand SourcePt} {fn : SourceFn} {tree : Tree} {state : State (R.setting src)}
  {original inputs : SValuation → Prop} {callers : List (Frame SourcePt)}
  {o : ObjId} {hd : Atomic} {next : SourcePt}

private theorem handles_eat {σ : StateSetting} {rd : ActReads σ} {fuel : Nat} {tag : Nat → String → String} :
    ∀ (ps : List (Tree × Nat)) {acts : List (Act σ)}, handleReads rd fuel tag ps = some acts → Formed.OperandActs acts
  | [], _, h => by
    rw [handleReads] at h
    obtain rfl := Option.some.inj h
    exact Formed.operand_nil
  | (p, i) :: ps, _, h => by
    rw [handleReads] at h
    obtain ⟨⟨walk, q⟩, gives, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.1 h
      obtain rfl := Option.some.inj eq
      exact Formed.operand_append ((Formed.operand_walks _ _).place _ p _ gives)
        (Formed.operand_cons rfl (handles_eat ps rest))
    · cases h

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
        m.store.placeExists place.place = true ∧ m.store.get? place.place = some (.owned (.handle i)))
    {tag : Nat → String → String} (ts : List (String × Tree)) (n : Nat)
    {walks done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (inside : ∀ z ∈ ts, z ∈ atomicTargets tree.stmt)
    (read : handleReads (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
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
    have read : handleReads (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (tree.stmt.tokens.length * 4 + 8) tag ((z.2, n) :: (ts.map (·.2)).zipIdx (n + 1)) = some walks := read
    rw [handleReads] at read
    obtain ⟨⟨acts, q⟩, gives, read⟩ := Option.bind_eq_some_iff.1 read
    dsimp only at read
    split at read
    · rename_i r root direct
      obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.1 read
      obtain rfl := Option.some.inj eq
      have split : done ++ (acts ++ .read (tag n "handle") r q.path :: tail) =
          done ++ (acts ++ [.read (tag n "handle") r q.path]) ++ tail := by simp
      rw [split] at edge ⊢
      obtain ⟨after, transfer⟩ := edge.before
      have all := H.formed _ transfer
      rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true, actsFormed_append,
        Bool.and_eq_true] at all
      obtain ⟨⟨formedDone, formedActs, one⟩, _⟩ := all
      simp only [State.actsFormed, Bool.and_true] at one
      have initial := wellFormed_iff.1 H.wellFormed
      have well0 := RootTypes.applyAll_wf h.laws initial formedDone
      have well1 := RootTypes.applyAll_wf h.laws well0 formedActs
      have known := states_referents h.laws (acceptedCodeFormed R src h.accepts h.reads)
        (Formed.accepted_wellFormed R src h.accepts h.reads h.laws) _ _ H.state
      have known1 := FormalsNamed.acts h.laws well0 formedActs (FormalsNamed.acts h.laws initial formedDone known)
      have mem := inside z List.mem_cons_self
      obtain ⟨sighted, place_⟩ := KnownReferents.handle_seen h.reads H.mem H.stands kind (List.mem_map_of_mem mem)
      obtain ⟨i, events, place, quiet, walk, exists_, handle⟩ := each z mem
      obtain ⟨b, out, reached, store', left⟩ := handle_taken expressions h.laws live found idle mode frames H.fn_
        (tree := tree.stmt) (rd := actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
        (fuel := tree.stmt.tokens.length * 4 + 8) (by rw [rowReads, H.stands]; exact List.mem_cons_self)
        (x := z.1) mem (.inl (sighted.place place_)) gives root direct along store valid.validWith edge.before
        well1.wellFormed known1 one walk exists_ handle
      refine ih (n + 1) (fun t there => inside t (List.mem_cons_of_mem _ there)) rest reached store' ?_ edge
      have same := (validAs_reads (acc := []) quiet).mp (left.2 valid)
      simp only [Act.formedIn, Bool.and_eq_true] at one
      have still := (readPlace_wf h.laws well1 (root := r) (fresh_name one.1.1)
        (subscripts_has (capturePath_subscripts one.1.2))).quiet
      intro x there
      apply same x
      rw [← still.roots]
      rw [State.applyAll_append, State.applyAll_append] at there
      exact there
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
        m.store.placeExists place.place = true ∧ m.store.get? place.place = some (.owned (.handle i)))
    {tag : Nat → String → String} {walks : List (Act (R.setting src))}
    (read : handleReads (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (tree.stmt.tokens.length * 4 + 8) tag ((atomicTargets tree.stmt).map (·.2)).zipIdx = some walks)
    (along : Along R src m prior s f state inputs [] (R.reading src m prior s f) inputs)
    (edge : OnEdge R src f state walks) :
    Formed.OperandActs walks ∧ ∃ a out, Along R src m prior s f state inputs walks a out ∧ a.store = m.store ∧
      (state.applyAll walks).formalsRooted = true ∧ ValidAs m s f.readAct [] (state.applyAll walks) a := by
  have eaten := handles_eat _ read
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
