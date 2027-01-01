module

public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Forms.RootNames
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.RootTypes.Proved
public import Whitefoot.StateProof.ExitView
public import Whitefoot.StateProof.Writes
public import Whitefoot.TypeProof.BoundaryDecode

/-!
# List slots during argument evaluation (#2122)

An argument may consume a value through a placed root. The reserved
slots lie outside those roots, even for indirect writes through a
captured range. This comparison needs no result from the callee.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed StateProof

section Slots

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {act : ActId} {i : Nat}

private theorem slot_apart {q : Place} {r : Root} {path : Path} (apart : q.root ≠ r) :
    q.overlaps ⟨r, path⟩ = false := by
  simp [Place.overlaps, Place.covers, apart, Ne.symm apart]

/-- A written path stays under the placed root, including a path
selected through an element of a captured range. -/
private theorem written_root (laws : StateLaws σ) {v : SValuation}
    (covers : CoversUnder σ st a v) {next : State σ} {root old : String}
    {ty : σ.Ty} {base p : Place} {q : Path} {h : Option Held}
    (w : Writes.Wrote st next a v root old ty base p q h) : p.root = base.root := by
  have lands := w.lands
  unfold Writes.Lands at lands
  cases hf : st.formal? root with
  | none =>
    have plain : st.projectionOf root = none := by unfold State.projectionOf; rw [hf]; rfl
    rw [plain] at lands
    rw [show p = ⟨base.root, base.path ++ q⟩ from lands]
  | some d =>
    rw [projection_of_formal hf] at lands
    by_cases mode : d.mode.isSome = true
    · rw [ite_eq_left mode] at lands
      dsimp only at lands
      obtain ⟨b, es, ks, j, e, tail, capture, found, _, atP⟩ := lands
      obtain ⟨z, located, agree⟩ := covers.2.2.2.1 (root, old) (mem_of_lookup _ w.rootVer)
      have same : a.place root = some z := located
      rw [w.place] at same
      cases same
      unfold RootAgreement at agree
      rw [hf] at agree
      dsimp only at agree
      obtain ⟨c, _, parts⟩ := Iterations.formalParts_of laws agree
      rw [parts.capture] at capture
      cases capture
      have held := parts.held
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at held
      obtain ⟨⟨⟨⟨_, eq⟩, _⟩, _⟩, _, _, all⟩ := held
      have cov := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 all e (List.mem_of_getElem? found))
      rw [atP, eq]
      exact (StateProof.covers_iff.1 cov.1).1
    · rw [ite_eq_right mode] at lands
      rw [show p = ⟨base.root, base.path ++ q⟩ from lands]

private theorem operand_slot (laws : StateLaws σ) (wf : st.WellFormed = true)
    {op : Act σ} (formed : op.formedIn st = true) (quiet : rooting op = false)
    {v : SValuation} (covers : CoversUnder σ st a v)
    (taken : ActTaken σ st v a b op)
    (off : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ (listSlot act i).root) :
    b.store.get? (listSlot act i) = a.store.get? (listSlot act i) := by
  cases op with
  | write root path kind ver =>
    have known : kind ≠ .effect := of_decide_eq_false (show decide (kind = .effect) = false from quiet)
    obtain ⟨p, h, _, there, gives, put, _⟩ := taken
    obtain ⟨old, _, _, _, w⟩ := Writes.write_wrote laws wf covers formed rfl rfl there gives
      (fun eq => absurd eq known) put
    apply get?_put_apart put
    apply slot_apart
    rw [written_root laws covers w]
    exact off (root, old) (mem_of_lookup _ w.rootVer) _ w.place
  | through ref path kind ver =>
    have known : kind ≠ .effect := of_decide_eq_false (show decide (kind = .effect) = false from quiet)
    obtain ⟨t, p, h, _, sel, one, _, there, gives, put, _⟩ := taken
    obtain ⟨_, _, targets, rest⟩ := Writes.selected_split one
    obtain ⟨old, _, _, _, w⟩ := Writes.through_wrote wf covers formed targets sel rest rfl rfl rfl
      there gives (fun eq => absurd eq known) put
    apply get?_put_apart put
    apply slot_apart
    rw [written_root laws covers w]
    exact off (t.root, old) (mem_of_lookup _ w.rootVer) _ w.place
  | constant | declare | atomic | binder | leave => cases quiet
  | branch => exact congrArg (fun z : ArrivalAt σ => z.store.get? (listSlot act i)) taken.2.2
  | _ => exact congrArg (fun z : ArrivalAt σ => z.store.get? (listSlot act i)) taken.1

/-- No intermediate store needs to agree with the initial one at an
owner the operand consumed. Only the reserved slot is compared. -/
theorem keeps_slot (laws : StateLaws σ) {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (admits : ∃ v, prior v ∧ CoversUnder σ st a v)
    (rootless : Rootless acts)
    (off : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ (listSlot act i).root) :
    b.store.get? (listSlot act i) = a.store.get? (listSlot act i) := by
  induction acts generalizing st a prior with
  | nil => cases taken; rfl
  | cons op acts ih =>
    obtain ⟨mid, _, head, tail⟩ := taken_split [op] taken
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have first := rootless_cons (rootless op List.mem_cons_self) rootless_nil
    have one : st.actsFormed [op] = true := by simp [State.actsFormed, formed.1]
    obtain ⟨wf', admitted⟩ := acts_covered laws head wf one admits
    have stay := (acts_keep laws head wf one admits).2.2
    obtain ⟨v, holds, covers⟩ := admits
    have performed : ∃ batch : List (String × Option Held),
        (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a mid op := by
      cases head <;> rename_i here rest <;> cases rest
      all_goals
        obtain ⟨batch, fresh, did⟩ := here v holds covers
        exact ⟨batch, fresh, by first | exact did | exact did.1⟩
    obtain ⟨batch, fresh, did⟩ := performed
    refine Eq.trans (ih tail wf' formed.2 admitted (fun x hx => rootless x (List.mem_cons_of_mem _ hx)) ?_)
      (operand_slot laws wf formed.1 (rootless op List.mem_cons_self) (coversUnder_supply batch fresh covers) did off)
    intro r mem p at_
    obtain ⟨r', mem', same⟩ := rootless_roots first st r mem
    rw [stay _ (unplaced first _), ← same] at at_
    exact off r' mem' p at_

end Slots

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}

/-- The ordinal contains digits alone. A
list slot is neither a parameter, a keyed binder, nor a referent. -/
theorem slot_absent (premises : DescribePremises w permits src env start received)
    (here : Here R src m prior s f strand fn s0 st0 inputs) (i : Nat) :
    ∀ r ∈ st0.roots, r.1 ≠ s!"#list{i}" := by
  have chars : (s!"#list{i}").toList = "#list".toList ++ (toString i).toList := by
    show ("#list" ++ toString i).toList = _
    rw [String.toList_append]
  have free : ∀ c, c ∉ "#list".toList → c.isDigit = false → c ∉ (s!"#list{i}").toList := by
    intro c no digit mem
    rw [chars] at mem
    exact Bool.false_ne_true (digit.symm.trans (L3.digits_toList i c ((List.mem_append.1 mem).resolve_left no)))
  have apart : ∀ x q, s!"#list{i}" ≠ binderName x q := by
    intro x q eq
    refine free '@' (by decide +kernel) (by decide) ?_
    rw [eq, RootTypes.binder_chars]
    exact List.mem_append_right _ List.mem_cons_self
  intro r mem same
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r.2) mem)
  have named := (RootTypes.roots_named R src premises.accepts premises.reads premises.laws here.mem).1
    f.point here.named here.caller st0 here.state r.1 ver found
  rw [same] at named
  rcases named with bind | ⟨y, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨k, eq⟩
  · rcases RootTypes.binding_root premises.reads here.mem bind with param | ⟨_, _, eq, _⟩
    · refine RootTypes.param_char premises.reads here.mem param (c := '#') (by decide) ?_
      rw [chars]
      exact List.mem_append_left _ (by decide +kernel)
    · exact apart _ _ eq
  · refine free '^' (by decide +kernel) (by decide) ?_
    rw [eq, referentName, String.toList_append]
    exact List.mem_append_right _ (by decide +kernel)
  · exact apart _ _ eq
  · exact apart _ _ eq
  · have head := RootTypes.constant_head k
    rw [← eq, chars] at head
    cases head

/-- At the start of the row, no state root occupies any result slot. -/
theorem slot_unplaced (premises : DescribePremises w permits src env start received)
    (others : OthersKeep R src env m prior) (here : Here R src m prior s f strand fn s0 st0 inputs) (i : Nat) :
    ∀ r ∈ st0.roots, ∀ p, (R.reading src m prior s f).place r.1 = some p →
      p.root ≠ (listSlot f.readAct i).root := by
  intro r mem p at_ is
  have own := others.placed s f here.ready st0 here.state r mem p at_ (.inl ⟨_, is⟩)
  exact slot_absent premises here i r mem (Root.binding.inj ((congrArg Place.root own).symm.trans is)).2

end Kernel.FormsProof.ListStage
