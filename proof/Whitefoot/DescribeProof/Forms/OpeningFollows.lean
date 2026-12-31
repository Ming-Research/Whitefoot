module

public import Whitefoot.DescribeProof.EntryRecords
public import Whitefoot.DescribeProof.Forms.AtomicOpening
public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.Forms.Made
public import Whitefoot.StateProof.Identities

/-!
# The versions follow the store through the acts that open an atomic block (part L8, #2123)

The acts add an object's state and a binding of the function's own, so each
reference parameter stays (`openings_formals`), and the store they lead to holds
the same as before. The versions of what the parameters refer to follow the
store as they did (`kept_follows`). The other acts of the edge need that the
record of the activation holds no reference into it, which is so of an
activation that waits (`waiting_outside`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.Extend

section Formals

variable {σ : StateSetting} {S T U : State σ} {root ver site : String} {ty : σ.Ty}

/-- A root that is new to a state is no reference parameter of it. -/
theorem new_formal (well : S.WellFormed = true) (fresh : S.placementFresh root = true) : S.formal? root = none := by
  cases eq : S.formal? root with
  | none => rfl
  | some d =>
    have entry := has_of_isVer (wf_known well _ (known_of_formal eq)).1
    rw [(placementFresh_parts fresh).2.1] at entry
    cases entry

/-- A state that gains one root that is no reference parameter keeps the parameters. -/
private theorem newest_formals (nodes : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (roots : T.roots = (root, ver) :: S.roots.filter (·.1 != root)) (new : S.formal? root = none)
    (own : T.formal? root = none) (others : ∀ r, r ≠ root → T.formal? r = S.formal? r) : KeepsFormals S T := by
  refine ⟨nodes, fun r => ?_, fun r u some_ => ?_⟩
  · by_cases same : r = root
    · rw [same, own, new]
    · exact others r same
  · have other : r ≠ root := by
      rintro rfl
      rw [new] at some_
      cases some_
    rw [roots]
    constructor
    · intro mem
      rcases List.mem_cons.1 mem with same | old
      · exact absurd (Prod.mk.inj same).1 other
      · exact (List.mem_filter.1 old).1
    · exact fun mem => List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem, bne_iff_ne.2 other⟩)

/-- The entry of a block keeps the reference parameters. -/
theorem atomic_formals (well : S.WellFormed = true) (formed : (Act.atomic root ver ty site : Act σ).formedIn S = true) :
    KeepsFormals S (S.perform (.atomic root ver ty site)) := by
  have shape := atomic_shape well formed
  have checks : (S.fresh ver && S.placementFresh root && !S.has (versionReadName ver []) &&
      (S.aliases.lookup (versionReadName ver [])).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty (versionReadName ver []) c).isSome) = true := formed
  simp only [Bool.and_eq_true] at checks
  refine newest_formals (fun n mem => ?_) shape.roots (new_formal well checks.1.1.1.2) shape.own fun r other => ?_
  · rw [shape.nodes]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
  · rw [formal?_eq, formal?_eq, shape.known, shape.names, lookup_filter_ne root r other]

/-- So does the declaration of a binding. -/
theorem declare_formals {x y : String} (well : S.WellFormed = true)
    (formed : (Act.declare x root y ver : Act σ).formedIn S = true) : KeepsFormals S (S.perform (.declare x root y ver)) := by
  obtain ⟨_, _, nodes, roots, _, _, known, names⟩ := declare_state formed
  have checks : (S.fresh ver && S.placementFresh root && S.readsVal y) = true := formed
  simp only [Bool.and_eq_true] at checks
  refine newest_formals (fun n mem => ?_) roots (new_formal well checks.1.2) ?_ fun r other =>
    declared_formal? known names other
  · rw [nodes]
    exact List.mem_cons_of_mem _ mem
  · rw [formal?_eq, names]
    simp

theorem opening_formals (laws : StateLaws σ) (well : WF S) {tag : String → String} {x binder : String} {sty rty : σ.Ty}
    (formed : S.actsFormed (openingActs tag x binder sty rty) = true) :
    KeepsFormals S (S.applyAll (openingActs tag x binder sty rty)) := by
  simp only [openingActs, State.actsFormed, Bool.and_true, Bool.and_eq_true] at formed
  obtain ⟨entry, form, bind⟩ := formed
  have well1 := RootTypes.perform_wf laws well entry
  have well2 := RootTypes.perform_wf laws well1 form
  exact (atomic_formals well.wellFormed entry).trans
    ((act_formals laws well1 form rfl rfl).trans (declare_formals well2.wellFormed bind))

/-- The acts of all the statement's objects keep them too. -/
theorem openings_formals (laws : StateLaws σ) : ∀ (ops : List (ObjectOpening σ)) {S : State σ}, WF S →
    S.actsFormed (ops.flatMap ObjectOpening.acts) = true → KeepsFormals S (S.applyAll (ops.flatMap ObjectOpening.acts))
  | [], _, _, _ => ⟨fun _ mem => mem, fun _ => rfl, fun _ _ _ => Iff.rfl⟩
  | op :: ops, S, well, formed => by
    have formed : S.actsFormed (op.acts ++ ops.flatMap ObjectOpening.acts) = true := formed
    rw [actsFormed_append, Bool.and_eq_true] at formed
    have rest := openings_formals laws ops (RootTypes.applyAll_wf laws well formed.1) formed.2
    show KeepsFormals S (S.applyAll (op.acts ++ ops.flatMap ObjectOpening.acts))
    rw [State.applyAll_append]
    exact (opening_formals laws well formed.1).trans rest

end Formals

section Follows

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}

/-- After acts that keep the reference parameters and lead to an arrival whose
store holds the same, the versions follow the store as before. -/
theorem kept_follows (laws : StateLaws σ) (well : S.WellFormed = true) {acts : List (Act σ)}
    (formed : S.actsFormed acts = true) (taken : ActsTaken σ S acts a b prior out)
    (kept : KeepsFormals S (S.applyAll acts)) (same : Alike a.store b.store)
    (follows : ∀ v, prior v → CoversUnder σ S a v → versionsFollow σ S v a = true) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w → versionsFollow σ (S.applyAll acts) w b = true := by
  cases acts with
  | nil =>
    cases taken
    exact follows
  | cons act acts =>
  intro w hw cover
  have after := acts_wellFormed laws well formed
  obtain ⟨mid, held, one, rest⟩ := taken_split [act] taken
  have both : (act.formedIn S && (S.perform act).actsFormed acts) = true := formed
  rw [Bool.and_eq_true] at both
  obtain ⟨nodes, next⟩ := StateProof.Identities.perform_ok laws well both.1
  obtain ⟨u, hu, later⟩ := StateProof.Identities.acts_keep laws rest next both.2 w hw
  obtain ⟨v, hv, covers, first⟩ := fromAct_keeps (from_one one u hu)
  have now : versionsFollow σ S v { a with store := b.store } = true :=
    (made_reads covers same (fun _ => trivial) (fun _ _ _ _ => trivial)).2.trans (follows v hv covers)
  exact follows_kept (a := { a with store := b.store }) well after kept
    (StateProof.Identities.keeps_trans first (StateProof.Identities.keeps_down well next nodes later)) rfl now cover

end Follows

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- What a frame's activation was entered with holds no reference into it, whatever
its strand waits for, once the strand owes no cleanup. -/
theorem waiting_outside (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) (live : m.ended = none) {s : StrandId}
    {st : Strand SourcePt} (found : m.strand? s = some st) {f : Frame SourcePt} (mem : f ∈ st.frames)
    (calm : st.pending = [])
    (read : f.readAct = f.act) :
    EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct := by
  have here := List.mem_of_find?_eq_some found
  have lands := h.lands free ex
  rcases frames_arrived prior m (fun n later sub => never_overlaps (lands.earlier ex sub)) ex live st here f mem with
    ⟨n, later, g, sub, ready, same⟩ | ⟨due, _⟩
  · rw [ExitOthers.strand_id found] at ready
    exact EntryRecords.outside_since_act lands ex sub ready
      ((Others.read_ready (lands.suffix ex sub) ready).trans (same.trans read.symm))
  · exact (due calm).elim

end Kernel.FormsProof
