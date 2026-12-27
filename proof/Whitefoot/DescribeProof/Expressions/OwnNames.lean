import Whitefoot.DescribeProof.ClauseReads.RootsCounter
import Whitefoot.DescribeProof.RootTypes.Proved
import Whitefoot.DescribeProof.RootsFrom
import Whitefoot.DescribeProof.VersionsKept

/-!
# The roots of the names a statement reads (part L8, #2182)

A name in scope stands for a binding of the function: a parameter, or a binder
keyed by its position. So its root is no reference parameter's referent, which
is what each formal of a state is (`referents_known`), and no temporary of a
self-tail call. An expression that reads a name therefore reads an ordinary root
(`OnEdge.named`).
-/

namespace Kernel
namespace DescribeProof

open StateProof RootTypes

/-! ## The formals of a state -/

section Formals

open RootsMade

variable {σ : StateSetting}

/-- Each formal of the state is the referent of a name. -/
def Referents (st : State σ) : Prop := ∀ e ∈ st.known, ∃ y, e.1 = referentName y

theorem Referents.of_known {st T : State σ} (h : Referents st) (known : T.known = st.known) : Referents T := by
  intro e mem
  rw [known] at mem
  exact h e mem

theorem Referents.ordinary {st : State σ} (h : Referents st) {r : String} (own : ∀ y, r ≠ referentName y) :
    st.formal? r = none := by
  cases formal : st.formal? r with
  | none => rfl
  | some d =>
    obtain ⟨y, is⟩ := h (r, d) (Growing.known_of_formal formal)
    exact absurd is (own y)

theorem perform_referents (laws : StateLaws σ) {st : State σ} {act : Act σ} (wf : st.WellFormed = true)
    (formed : act.formedIn st = true) (h : Referents st) : Referents (st.perform act) := by
  by_cases keeps : keepsRoots act = true
  · exact h.of_known (act_from laws wf formed keeps).known
  cases act with
  | declare x root y ver =>
    refine h.of_known ?_
    show (st.declare x root y ver).known = st.known
    unfold State.declare
    dsimp only
    split
    · next ty _ => exact Extend.addNode_known st ver (.ver (.value (st.canon y))) ty
    · rfl
  | atomic root ver ty site =>
    intro e mem
    rw [(atomic_from st root ver ty site).1] at mem
    exact h e (List.mem_filter.1 mem).1
  | leave root =>
    intro e mem
    have mem : e ∈ st.known.filter (·.1 != root) := mem
    exact h e (List.mem_filter.1 mem).1
  | _ => exact absurd rfl keeps

theorem applyAll_referents (laws : StateLaws σ) : ∀ (acts : List (Act σ)) {st : State σ}, st.WellFormed = true →
    st.actsFormed acts = true → Referents st → Referents (st.applyAll acts)
  | [], _, _, _, h => h
  | act :: acts, st, wf, formed, h => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact applyAll_referents laws acts (Identities.perform_ok laws wf formed.1).2 formed.2
      (perform_referents laws wf formed.1 h)

theorem entry_referents (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    Referents (stateAtEntry σ sig) := by
  have w := Extend.wellFormed_iff.1 (entryRoots_wellFormed laws formed)
  have q : Extend.Quiet (entryRoots σ sig) (stateAtEntry σ sig) := by
    unfold stateAtEntry
    dsimp only
    have h0 := Extend.valuesFor_inv laws w
      ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups
      (entryRoots σ sig).rootVer (some (entryUses σ sig))
    generalize (entryRoots σ sig).valuesFor
      ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups
      (entryRoots σ sig).rootVer (some (entryUses σ sig)) = p at h0 ⊢
    obtain ⟨t, m⟩ := p
    have h1 := addMapped_fold h0.wf m .entry (fun i => s!"entry requirement {i}") sig.contract.requires
    have h2 := addMapped_fold h1.2 m .entry (fun i => s!"entry invariant {i}") (entryInvariants σ sig)
    exact (h0.quiet.trans h1.1).trans h2.1
  intro e mem
  rw [q.known, (entryRoots_shape formed).known] at mem
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 mem
  exact ⟨p.1, rfl⟩

theorem join_known {j : String} {fork : State σ} {inputs : List (State σ)} (some_ : inputs ≠ []) :
    (join σ j fork inputs).known = fork.known := by
  obtain ⟨k, first, _, stages⟩ := JoinStages.join_stages (j := j) (fork := fork) (inputs := inputs) some_
  have versions : (JoinStages.versionsOf j fork inputs first).known = fork.known := by
    unfold JoinStages.versionsOf joinVersions
    refine Extend.foldl_inv (fun t : State σ => t.known = fork.known) _ (fun t e _ h => ?_) _ rfl
    unfold joinVersion
    split
    · exact (Extend.addNode_known t _ _ _).trans h
    · exact h
  have placed : (JoinStages.placesOf j fork inputs first).1.known = fork.known :=
    (JoinStages.joinPlaces_grows j fork _ _ _).1.known.trans versions
  have whole : (joinWhole σ j fork inputs).known = fork.known := by
    rw [stages]
    split
    · exact placed
    · exact (JoinStages.joinBounds_grows j fork _ _ _ _).known.trans placed
  exact (foldl_from (fun s ver => from_grows (JoinStages.verParts_grows fork _ s ver)) _ _).known.trans whole

/-- Each formal of a state of an accepted program's code is the referent of a
name. -/
theorem referents_known (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) :
    ∀ p st, stateAt (R.symbolic src) (R.derives src) p = some st → Referents st := by
  have wellFormed := Formed.accepted_wellFormed R src accepts reads laws
  have after : ∀ {p s} {acts : List (Act (R.setting src))}, stateAt (R.symbolic src) (R.derives src) p = some s →
      s.actsFormed acts = true → (s.applyAll acts).WellFormed = true :=
    fun at_ formed => (Identities.acts_ok laws _ _ (wellFormed _ _ at_) formed).2
  refine Formed.states_induction (acceptedCodeFormed R src accepts reads) (fun _ st => Referents st)
    (fun _ st h => Referents.of_known h (FormsProof.readMeasures_kept st).known) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ sig _ formed => entry_referents laws formed
  · exact fun _ _ _ acts _ _ at_ h formed => applyAll_referents laws acts (wellFormed _ _ at_) formed h
  · intro _ _ _ _ _ _ _ _ _ h formed _
    refine Referents.of_known h (join_known fun none_ => ?_)
    rw [none_] at formed
    simp [joinFormed] at formed
  · intro _ _ _ acts h _ s _ at_ known formed header
    have made := FormsProof.header_made laws (R.derives src) (after at_ formed) header
    have same := (FormsProof.readMeasures_kept (Kernel.header (R.setting src) (R.derives src) (s.applyAll acts) h)).known
    exact (applyAll_referents laws acts (wellFormed _ _ at_) formed known).of_known (same.symm.trans made.known)
  · intro _ _ _ before info afters s _ at_ known formed call rest
    have returned := after at_ formed
    have wf : (callContinuation (R.setting src) (s.applyAll before) info).WellFormed = true :=
      ((transfersExtend (R.setting src) (R.derives src) laws).2.2.2.2.1 _ info returned call).2
    exact applyAll_referents laws afters wf rest
      ((applyAll_referents laws before (wellFormed _ _ at_) formed known).of_known (call_from laws returned call).known)
  · intro _ _ _ acts inv site _ _ at_ known formed
    exact (applyAll_referents laws acts (wellFormed _ _ at_) formed known).of_known
      (invariant_from laws (R.derives src) (after at_ formed) inv site).known

/-- A row may resume after an operation. Its continuation keeps the known
referents of the state in which its arguments finished. -/
theorem _root_.Kernel.EdgeFrom.formed {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {st : State (R.setting src)}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (h : EdgeFrom R src m prior s f st a inputs) : st.WellFormed = true ∧ Referents st := by
  have wf := Formed.accepted_wellFormed R src accepts reads laws
  have known := referents_known R src accepts reads laws
  cases h with
  | point _ _ state _ => exact ⟨wf _ _ state, known _ _ state⟩
  | called q before after info st _ _ _ _ _ _ into state _ _ _ _ =>
    have at_ : stateAt (R.symbolic src) (R.derives src) (SPt.of f.point) = some st := state
    have formed := (acceptedCodeFormed R src accepts reads).2 q
      (RootsLive.listed_order accepts reads (RootsLive.into_listed reads into fun eq => by cases eq))
    unfold SymCode.formedAt at formed
    dsimp only at formed
    rw [into, Bool.and_eq_true] at formed
    have call := formed.2
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at call
    have start := wf _ _ at_
    have returned := (Identities.acts_ok laws before st start call.1.1).2
    exact ⟨((transfersExtend (R.setting src) (R.derives src) laws).2.2.2.2.1 _ info returned call.1.2).2,
      (applyAll_referents laws before start call.1.1 (known _ _ at_)).of_known
        (call_from laws returned call.1.2).known⟩

end Formals

/-! ## The names of a reading -/

section Names

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn}

/-- The root is that of a parameter or of a binder of the function's body. -/
def BindingRoot (fn : SourceFn) (r : String) : Prop := r ∈ fn.params ∨ ∃ x q, r = binderName x q

theorem BindingRoot.no_referent (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) {r : String}
    (h : BindingRoot fn r) (y : String) : r ≠ referentName y := by
  rcases h with h | ⟨x, q, rfl⟩
  · intro e
    refine param_char reads hf h (c := '^') (by decide) ?_
    rw [e, referentName, String.toList_append, show "^".toList = ['^'] by decide]
    exact List.mem_append_right _ List.mem_cons_self
  · exact binder_no_referent x y q

/-- A binding of the function's own is where the activation keeps it. -/
theorem BindingRoot.own (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) {r : String}
    (h : BindingRoot fn r) : referentBinding r = none := by
  unfold referentBinding
  split
  · next rest ends =>
    refine absurd ?_ (h.no_referent reads hf (String.ofList rest.reverse))
    refine String.toList_injective ?_
    rw [referentName, String.toList_append, show "^".toList = ['^'] by decide, String.toList_ofList,
      ← List.reverse_reverse r.toList, ends, List.reverse_cons]
  · rfl

theorem temporary_chars (i : Nat) : (tempName "arg" i).toList = '$' :: 'a' :: 'r' :: 'g' :: (toString i).toList := by
  show ("$" ++ "arg" ++ toString i).toList = _
  rw [String.toList_append, show ("$" ++ "arg").toList = ['$', 'a', 'r', 'g'] by decide]
  rfl

theorem BindingRoot.no_temporary (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) {r : String}
    (h : BindingRoot fn r) (i : Nat) : r ≠ tempName "arg" i := by
  rcases h with h | ⟨x, q, rfl⟩
  · intro e
    refine param_char reads hf h (c := '$') (by decide) ?_
    rw [e, temporary_chars]
    exact List.mem_cons_self
  · intro e
    have mem : '@' ∈ (tempName "arg" i).toList := by
      rw [← e, binder_chars]
      exact List.mem_append_right _ List.mem_cons_self
    rw [temporary_chars] at mem
    rcases List.mem_cons.1 mem with h | mem
    · exact absurd h (by decide)
    rcases List.mem_cons.1 mem with h | mem
    · exact absurd h (by decide)
    rcases List.mem_cons.1 mem with h | mem
    · exact absurd h (by decide)
    rcases List.mem_cons.1 mem with h | mem
    · exact absurd h (by decide)
    · exact absurd (CallReads.digits_of i '@' mem) (by decide)

/-- A name a reading of a statement gives a root stands for a binding of the
function. -/
theorem reading_root (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns) {pt : SourcePt} {tree : Tree}
    {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) {x r : String}
    (scope : List.lookup x rd.names = some r) : BindingRoot fn r := by
  have in_scope : ∀ {pos : SPos}, pos ∈ fnPositions fn → (x, r) ∈ scopeAt fn pos → BindingRoot fn r := by
    intro pos here mem
    unfold scopeAt at mem
    have bound : r ∈ bindingRoots fn := by
      rcases scope_from (Tree.sizeList fn.body) fn.body [] pos _ here (x, r) mem with h | ⟨p, s, hp, hs, hi⟩
      · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
        cases e
        exact List.mem_append_left _ (List.mem_reverse.1 hp)
      · exact introduced_root (e := (x, r)) hp hs hi
    rcases binding_root reads hf bound with param | ⟨y, p, is, _⟩
    · exact .inl param
    · exact .inr ⟨y, p, is⟩
  have mem := StateProof.mem_of_lookup _ scope
  unfold rowReads at listed
  split at listed
  · cases listed
  · next s0 hs =>
    have here : pt.pos ∈ fnPositions fn := mem_bodyPositions hs
    dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact in_scope here mem
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        have mem : (x, r) ∈ mv.names pt.pos ++ scopeAt fn pt.pos := mem
        rcases List.mem_append.1 mem with held | mem
        · unfold PartMove.names at held
          obtain ⟨⟨y, _⟩, _, is⟩ := List.mem_map.1 held
          cases is
          exact .inr ⟨_, _, rfl⟩
        · exact in_scope here mem
      · split at listed
        · cases List.mem_singleton.1 listed
          have mem : (x, r) ∈ boundIn s0.stmt 0 (pt.pos ++ [0]) ++ scopeAt fn pt.pos := mem
          rcases List.mem_append.1 mem with bound | mem
          · obtain ⟨_, _, is⟩ := List.mem_map.1 bound
            cases is
            exact .inr ⟨_, _, rfl⟩
          · exact in_scope here mem
        · cases listed

end Names

/-! ## On an edge -/

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {fn : SourceFn} {acts : List (Act (R.setting src))} {st : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}

/-- Part of the way along an edge, a name that a reading of the point gives a
root stands for an ordinary root, which is no parameter's referent and no
temporary of a self-tail call. -/
theorem _root_.Kernel.OnEdge.named (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (found : (R.source src).fn? f.point.fn = some fn) (edge : OnEdge R src m prior s f acts st a held)
    {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {x r : String}
    (scope : List.lookup x rd.names = some r) : st.formal? r = none ∧ referentBinding r = none ∧
      ∀ i, r ≠ tempName "arg" i := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have root := reading_root reads hf listed scope
  obtain ⟨st0, _, before, after, _, transfer, rfl, from_, _⟩ := edge
  have all := transfers_formed R src accepts reads _ st0 _ transfer
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at all
  obtain ⟨wf, roots⟩ := from_.formed accepts reads laws
  have known := applyAll_referents laws before wf all.1.1 roots
  exact ⟨known.ordinary fun y => root.no_referent reads hf y, root.own reads hf, root.no_temporary reads hf⟩

end DescribeProof
end Kernel
