module

public import Whitefoot.DescribeProof.ArgumentNodes
public import Whitefoot.StateProof.Values

/-! # Replaying independent argument reads after earlier operands -/

@[expose] public section

namespace Kernel.DescribeProof.ArgumentReplay

open StateProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {st T : State σ} {v w : SValuation}
  {a a' b b' : ArrivalAt σ} {act : Act σ}

/-- Only the stores and addresses used by argument evaluation need agree.
In particular a capture uses the entry store even after an earlier move. -/
structure Agree (st : State σ) (a a' : ArrivalAt σ) (v w : SValuation) : Prop where
  entry : a.entry = a'.entry
  store : a.store = a'.store
  place : a.place = a'.place
  took : a.took = a'.took
  memo : evalAll σ v st = evalAll σ w st

theorem Agree.independent (eq : Agree st a a' v w) {x root : String} {path : SPath}
    (left : independentRead σ st v a x root path = true)
    (right : independentRead σ st w a' x root path = true) :
    v.own x = w.own x := by
  rw [ValueActs.independentRead_own left, ValueActs.independentRead_own right]
  simp only [formalPlace, ArrivalAt.capture, eq.place, eq.entry, eq.store, eq.memo]

/-- Account for the fresh values at the witnesses of ActTaken, before
ActOutput changes the valuation. -/
def Determines (st : State σ) (act : Act σ) : Prop :=
  ∀ {a a' b b' : ArrivalAt σ} {v w : SValuation}, Agree st a a' v w →
    CoversUnder σ st a v → CoversUnder σ st a' w →
    ActTaken σ st v a b act → ActTaken σ st w a' b' act →
    ∀ n ∈ (st.perform act).nodes, ¬ Computed n.kind → n ∉ st.nodes →
      (st.perform act).isVal n.name = true ∧
      contentIn (evalAll σ v (st.perform act)) n.name =
      contentIn (evalAll σ w (st.perform act)) n.name

theorem Computes.determines (comp : Computes st (st.perform act)) : Determines st act := by
  intro _ _ _ _ _ _ _ _ _ _ _ n hn bad fresh
  exact False.elim (fresh (comp n hn bad))

private theorem step_fields (arg : argumentAct act = true) (taken : ActTaken σ st v a b act) :
    b.entry = a.entry ∧ b.place = a.place ∧ b.took = a.took := by
  rcases PassedLive.argument_act_cases arg with ⟨root, ver, rfl⟩ | ⟨_, quiet⟩
  · obtain ⟨_, _, _, _, _, _, fixed, _⟩ := taken
    exact ⟨fixed.1, fixed.2.1, fixed.2.2.1⟩
  · rw [(quiet _ _ _ _).2 taken]
    exact ⟨rfl, rfl, rfl⟩

theorem Agree.step (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : act.formedIn st = true) (arg : argumentAct act = true)
    (det : Determines st act) (eq : Agree st a a' v w)
    (cv : CoversUnder σ st a v) (cw : CoversUnder σ st a' w)
    (left : ActTaken σ st v a b act) (right : ActTaken σ st w a' b' act)
    {u z : SValuation} (out : ActOutput st act v u) (out' : ActOutput st act w z)
    (cu : CoversUnder σ (st.perform act) b u) (cz : CoversUnder σ (st.perform act) b' z) :
    Agree (st.perform act) b b' u z := by
  obtain ⟨e, p, t⟩ := step_fields arg left
  obtain ⟨e', p', t'⟩ := step_fields arg right
  have places := p.trans (eq.place.trans p'.symm)
  have choices := t.trans (eq.took.trans t'.symm)
  refine ⟨e.trans (eq.entry.trans e'.symm), ?_, places, choices, ?_⟩
  · rcases PassedLive.argument_act_cases arg with ⟨root, ver, rfl⟩ | ⟨_, quiet⟩
    · obtain ⟨_, here, put, _⟩ := PassedLive.move_taken formed left cv.2.1
      obtain ⟨_, there, put', _⟩ := PassedLive.move_taken formed right cw.2.1
      rw [eq.place] at here
      obtain rfl := Option.some.inj (here.symm.trans there)
      rw [eq.store] at put
      exact Option.some.inj (put.symm.trans put')
    · rw [(quiet _ _ _ _).2 left, (quiet _ _ _ _).2 right, eq.store]
  · obtain ⟨sub, well⟩ := Identities.perform_ok laws wf formed
    apply memo_eq well (cu.2.1.trans (places.trans cz.2.1.symm)) (cu.1.trans (choices.trans cz.1.symm))
    intro n hn bad
    by_cases old : n ∈ st.nodes
    · rw [content_sub u wf well sub n old, content_sub z wf well sub n old,
        ← out.1 n old, ← out'.1 n old, eq.memo]
    · obtain ⟨val, same⟩ := det eq cv cw left right n hn bad old
      exact (out.2 _ val).symm.trans (same.trans (out'.2 _ val))

private theorem own_node (well : T.WellFormed = true) {n : SNode σ} (hn : n ∈ T.nodes)
    (kind : n.kind = .val .own) (own : v.own n.name = w.own n.name) :
    T.isVal n.name = true ∧
      contentIn (evalAll σ v T) n.name = contentIn (evalAll σ w T) n.name := by
  obtain ⟨nr, ro, _⟩ := wf_parts well
  refine ⟨isVal_of_node nr hn kind, ?_⟩
  rw [evalAll_eq, evalAll_eq, fold_content v _ _ nr ro n hn, fold_content w _ _ nr ro n hn]
  simp only [evalNode, nodeContent, kind, own]

private theorem read_new {x root : String} {path : SPath} {n : SNode σ}
    (hn : n ∈ (st.readPlace x root path).nodes) (bad : ¬ Computed n.kind)
    (fresh : n ∉ st.nodes) :
    st.versionRead root path = false ∧ n.name = x ∧ n.kind = .val .own := by
  unfold State.readPlace at hn
  split at hn
  · exact False.elim (fresh (Computes.readInto _ _ _ n hn bad))
  · rename_i no
    split at hn
    · rw [addValue_nodes] at hn
      unfold State.addNode at hn
      split at hn
      · contradiction
      · rcases List.mem_cons.mp hn with rfl | old
        · exact ⟨by simpa using no, rfl, rfl⟩
        · contradiction
    · contradiction

private theorem measured_new {x root m : String} {path : SPath} {n : SNode σ}
    (hn : n ∈ (st.readMeasured x root path m).nodes) (bad : ¬ Computed n.kind)
    (fresh : n ∉ st.nodes) :
    st.versionRead root path = false ∧ st.measureKnown root path m = false ∧
      n.name = x ∧ n.kind = .val .own := by
  unfold State.readMeasured at hn
  split at hn
  · rename_i use
    obtain ⟨off, name, kind⟩ := read_new hn bad fresh
    exact ⟨off, by simpa [off] using use, name, kind⟩
  · split at hn
    · contradiction
    · split at hn
      · contradiction
      · dsimp only at hn
        split at hn
        · rw [alias_nodes] at hn
          contradiction
        · apply False.elim
          apply fresh
          refine Computes.node _ _ _ ?_ n hn bad
          split <;> trivial

theorem read_determined (laws : StateLaws σ) (wf : st.WellFormed = true)
    {x root : String} {path : SPath} (formed : (Act.read x root path).formedIn st = true) :
    Determines st (.read x root path) := by
  intro a a' b b' v w eq _ _ left right n hn bad fresh
  obtain ⟨off, name, kind⟩ := read_new (st := st) (x := x) (root := root) (path := path) hn bad fresh
  obtain ⟨_, _, _, _, l, _⟩ := left
  obtain ⟨_, _, _, _, r, _⟩ := right
  simp only [off, Bool.false_or] at l r
  apply own_node (Identities.perform_ok laws wf formed).2 hn kind
  rw [name]
  exact eq.independent l r

theorem measure_determined (laws : StateLaws σ) (wf : st.WellFormed = true)
    {x root m : String} {path : SPath} (formed : (Act.measureAt x root path m).formedIn st = true) :
    Determines st (.measureAt x root path m) := by
  intro a a' b b' v w eq _ _ left right n hn bad fresh
  have first := Computes.measure (st := st.readMeasured (st.measuredName x) root path m)
    x (st.measuredName x) m n hn bad
  obtain ⟨off, unknown, name, kind⟩ := measured_new first bad fresh
  obtain ⟨_, _, _, l, _⟩ := left
  obtain ⟨_, _, _, r, _⟩ := right
  simp only [off, unknown, Bool.false_or] at l r
  apply own_node (Identities.perform_ok laws wf formed).2 hn kind
  rw [name]
  exact eq.independent l r

/-- Reads and moves can be interleaved. A descriptor and its following
capture must be compared together, so this class excludes a bare own. -/
inductive ReadAct : Act σ → Prop
  | lit (x y ty) : ReadAct (.lit x y ty)
  | read (x r p) : ReadAct (.read x r p)
  | through (x r p) : ReadAct (.readThrough x r p)
  | measure (x r p m) : ReadAct (.measureAt x r p m)
  | measuredThrough (x r p m) : ReadAct (.measureThrough x r p m)
  | length (x r) : ReadAct (.lengthOf x r)
  | move (r ver) : ReadAct (.write r [] .consumed ver)

theorem ReadAct.determines (arg : ReadAct act) (laws : StateLaws σ)
    (wf : st.WellFormed = true) (formed : act.formedIn st = true) : Determines st act := by
  cases arg with
  | read => exact read_determined laws wf formed
  | measure => exact measure_determined laws wf formed
  | lit x y ty => exact Computes.determines (Computes.literal x y ty)
  | through x r p => exact Computes.determines (Computes.through x r p)
  | measuredThrough x r p m =>
    apply Computes.determines
    exact (Computes.measuredThrough (st := st) (st.measuredName x) r p m).trans
      (Computes.measure x (st.measuredName x) m)
  | length x r => exact Computes.determines (Computes.lengthOf x r)
  | move r ver => exact Computes.determines (Computes.consume r ver formed)

theorem replay_reads {acts : List (Act σ)} {u z : SValuation}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (reads : ∀ act ∈ acts, ReadAct act)
    (eq : Agree st a a' v w) (cv : CoversUnder σ st a v) (cw : CoversUnder σ st a' w)
    (left : ActInputs σ st acts a b v u) (right : ActInputs σ st acts a' b' w z) :
    Agree (st.applyAll acts) b b' u z := by
  induction acts generalizing st a a' v w with
  | nil => cases left; cases right; exact eq
  | cons act acts ih =>
    cases left with
    | cons fresh one out cover rest =>
      cases right with
      | cons fresh' two out' cover' rest' =>
        obtain ⟨first, later⟩ := RootTypes.formed_cons formed
        have read := reads act List.mem_cons_self
        have arg : argumentAct act = true := by cases read <;> rfl
        refine ih (Identities.perform_ok laws wf first).2 later
          (fun x hx => reads x (List.mem_cons_of_mem _ hx)) ?_ cover cover' rest rest'
        refine Agree.step laws wf first arg (read.determines laws wf first) ?_
          (coversUnder_supply _ fresh cv) (coversUnder_supply _ fresh' cw) one two out out' cover cover'
        exact ⟨eq.entry, eq.store, eq.place, eq.took, by
          rw [evalAll_supply _ _ _ fresh, evalAll_supply _ _ _ fresh', eq.memo]⟩

theorem read_operands {acts : List (Act σ)} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (reads : ∀ act ∈ acts, ReadAct act)
    (info : CallInfo σ) (prior : SValuation → Prop) : OperandsDetermined st acts info a prior := by
  intro u _ cu b b' v w left right name x _
  have eq : Agree st a a u u := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [(replay_reads laws wf formed reads eq cu cu left right).memo]

end Kernel.DescribeProof.ArgumentReplay
