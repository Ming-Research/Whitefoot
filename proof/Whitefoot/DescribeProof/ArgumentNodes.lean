module

public import Whitefoot.DescribeProof.ArgumentReplay

/-! # Argument nodes computed from earlier values and the selected path -/

@[expose] public section

namespace Kernel.DescribeProof.ArgumentReplay

open StateProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {st T : State σ} {v w : SValuation}

/-- A node may use earlier contents, the binding addresses and join choices.
In particular, this does not include an arbitrary fresh owned input. -/
def Computed (k : NodeKind) : Prop :=
  match k with
  | .val (.lit ..) | .val (.read ..) | .val (.slot ..) | .val (.refRead ..)
  | .val (.extent ..) | .val (.measure ..) | .ver (.write _ [] .consumed) => True
  | _ => False

theorem computed_eq (place : v.place = w.place) (took : v.took = w.took)
    (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty)
    (n : SNode σ) (ok : Computed n.kind) :
    evalNode σ v memo tyOf n = evalNode σ w memo tyOf n := by
  have hs : ∀ origin, RefRead.selected origin v memo = RefRead.selected origin w memo := by
    intro origin
    funext r
    simp only [RefRead.selected, RefTarget.selected, SValuation.holds, took]
  unfold Computed at ok
  split at ok <;> try contradiction
  all_goals
    rename_i kind
    simp only [evalNode, nodeContent, kind, hs, RefRead.content, RangeSource.read, place, took]

/-- Compare the folds from oldest to newest. A capture can instead be
justified by its actual content in the completed state. -/
theorem fold_eq
    (tyOf : String → Option σ.Ty) (ns : List (SNode σ))
    (unique : noRepeat (ns.map (·.name)) = true)
    (same : ∀ n ∈ ns, ∀ memo,
      contentIn (foldMemo σ v tyOf ns) n.name = evalNode σ v memo tyOf n →
      contentIn (foldMemo σ w tyOf ns) n.name = evalNode σ w memo tyOf n →
      evalNode σ v memo tyOf n = evalNode σ w memo tyOf n) :
    foldMemo σ v tyOf ns = foldMemo σ w tyOf ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨fresh, rest⟩ := noRepeat_cons unique
    have tail := ih rest (by
      intro m hm memo
      have step := same m (List.mem_cons_of_mem _ hm) memo
      have ne := ne_of_noRepeat fresh hm
      rw [foldMemo_cons, foldMemo_cons, contentIn_cons_ne _ _ ne, contentIn_cons_ne _ _ ne] at step
      exact step)
    have head := same n List.mem_cons_self (foldMemo σ w tyOf ns)
    rw [foldMemo_cons, foldMemo_cons, contentIn_cons_self, contentIn_cons_self, tail] at head
    rw [foldMemo_cons, foldMemo_cons, tail, head rfl rfl]

theorem memo_eq (wf : T.WellFormed = true) (place : v.place = w.place) (took : v.took = w.took)
    (same : ∀ n ∈ T.nodes, ¬ Computed n.kind →
      contentIn (evalAll σ v T) n.name = contentIn (evalAll σ w T) n.name) :
    evalAll σ v T = evalAll σ w T :=
  fold_eq T.tyOf T.nodes (wf_parts wf).1 fun n hn memo l r => by
    by_cases ok : Computed n.kind
    · exact computed_eq place took memo T.tyOf n ok
    · exact l.symm.trans ((same n hn ok).trans r)

def Computes (st T : State σ) : Prop :=
  ∀ n ∈ T.nodes, ¬ Computed n.kind → n ∈ st.nodes

namespace Computes

theorem same (h : T.nodes = st.nodes) : Computes st T := by
  intro n hn _
  rwa [h] at hn

theorem trans {U : State σ} (a : Computes st T) (b : Computes T U) : Computes st U :=
  fun n hn bad => a n (b n hn bad) bad

theorem node (x : String) (k : NodeKind) (ty : σ.Ty) (ok : Computed k) :
    Computes st (st.addNode x k ty) := by
  unfold State.addNode
  split
  · exact same rfl
  · intro n hn bad
    rcases List.mem_cons.mp hn with rfl | old
    · exact False.elim (bad ok)
    · exact old

theorem value (x : String) (sv : SVal) (ty : σ.Ty) (ok : Computed (.val sv)) :
    Computes st (st.addValue x sv ty) :=
  (node (st := st) x (.val sv) ty ok).trans (same (addValue_nodes st x sv ty))

theorem reuse (x : String) (sv : SVal) (ty : σ.Ty) (ok : Computed (.val sv)) :
    Computes st (st.addSame x sv ty) := by
  unfold State.addSame
  split
  · exact same ((addTypeFacts_nodes _ _ _ _).trans (alias_nodes _ _ _))
  · exact value x sv ty ok

theorem literal (x : String) (y : Owned) (ty : σ.Ty) :
    Computes st (st.perform (.lit x y ty)) :=
  value x (.lit y) ty trivial

theorem lengthOf (x ref : String) : Computes st (st.perform (.lengthOf x ref)) :=
  reuse x (.extent (st.canon ref)) (σ.int 64 false) trivial

theorem readVer (x ver : String) (path : SPath) : Computes st (st.readVer x ver path) := by
  unfold State.readVer
  dsimp only
  split
  · exact same rfl
  · split
    · exact same ((addTypeFacts_nodes _ _ _ _).trans (alias_nodes _ _ _))
    · exact value _ _ _ trivial

theorem readInto (x root : String) (path : SPath) : Computes st (st.readInto x root path) := by
  unfold State.readInto
  repeat' split
  all_goals first | exact same rfl | exact readVer _ _ _ | exact value _ _ _ trivial

theorem through (x ref : String) (path : SPath) : Computes st (st.readThrough x ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact same rfl
    | exact readVer _ _ _
    | exact same ((addTypeFacts_nodes _ _ _ _).trans (alias_nodes _ _ _))
    | exact value _ _ _ trivial

theorem measuredThrough (x ref : String) (path : SPath) (m : String) :
    Computes st (st.readMeasuredThrough x ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact through _ _ _
  · split
    · exact same rfl
    · split
      · exact same (alias_nodes _ _ _)
      · apply node
        unfold State.refReadValue
        repeat' split
        all_goals trivial

theorem measure (x y m : String) : Computes st (st.measureOf x y m) := by
  unfold State.measureOf
  dsimp only
  split
  · refine (reuse x (.measure (st.canon y) m) (σ.int 64 false) trivial).trans (same ?_)
    rw [foldl_preserves State.nodes]
    rintro s ⟨f, i⟩
    exact addFact_nodes _ _ _ _ _
  · exact same rfl

theorem consume (root ver : String) (formed : (Act.write root [] .consumed ver).formedIn st = true) :
    Computes st (st.perform (.write root [] .consumed ver)) := by
  have plain : st.projectionOf root = none := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have both : st.projectionOf root = none ∧ st.passedKept root = true := by simpa using formed.1.2
    exact both.1
  change Computes st (st.write root [] .consumed ver)
  unfold State.write
  split
  · rename_i old _
    split
    · rename_i ty _
      simp only [State.writeVersion, plain]
      exact (node (st := st) ver (.ver (.write old [] .consumed)) ty trivial).trans (same rfl)
    · exact same rfl
  · exact same rfl

end Computes

variable {acts : List (Act σ)} {a b : ArrivalAt σ} {u : SValuation}

private theorem trace_positions (trace : ActInputs σ st acts a b u v)
    (reads : ArgumentActs acts) (cov : CoversUnder σ st a u) :
    v.place = a.place ∧ v.took = a.took := by
  induction trace with
  | nil => exact ⟨cov.2.1, cov.1⟩
  | @cons s act rest start middle finish input output last batch fresh taken kept cover more ih =>
    have next := ih (fun x hx => reads x (List.mem_cons_of_mem _ hx)) cover
    rcases PassedLive.argument_act_cases (reads act List.mem_cons_self) with
      ⟨root, ver, rfl⟩ | ⟨_, quiet⟩
    · obtain ⟨_, _, _, _, _, _, fixed, _⟩ := taken
      exact ⟨next.1.trans fixed.2.1, next.2.trans fixed.2.2.1⟩
    · rw [(quiet _ _ _ _).2 taken] at next
      exact next

/-- Compare all the operands once the fresh captures and independent
reads agree. Reusing an earlier node does not require a new witness. -/
theorem determined_of_new (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (reads : ArgumentActs acts)
    (info : CallInfo σ) (prior : SValuation → Prop)
    (new : ∀ u, prior u → CoversUnder σ st a u → ∀ b b' v w,
      ActInputs σ st acts a b u v → ActInputs σ st acts a b' u w →
      ∀ n ∈ (st.applyAll acts).nodes, ¬ Computed n.kind → n ∉ st.nodes →
        contentIn (evalAll σ v (st.applyAll acts)) n.name =
        contentIn (evalAll σ w (st.applyAll acts)) n.name) :
    OperandsDetermined st acts info a prior := by
  intro u hu cov b b' v w left right
  obtain ⟨p, t⟩ := trace_positions left reads cov
  obtain ⟨q, r⟩ := trace_positions right reads cov
  have well := (Identities.acts_ok laws acts st wf formed).2
  have eq := memo_eq well (p.trans q.symm) (t.trans r.symm) (by
    intro n hn bad
    by_cases old : n ∈ st.nodes
    · exact old_node laws wf formed left right n old
    · exact new u hu cov b b' v w left right n hn bad old)
  intro name x _
  rw [eq]

/-- A sequence of computed reads and moves needs no equality of fresh
inputs. Check each read in the state left by the preceding acts. -/
def ComputedActs (st : State σ) : List (Act σ) → Prop
  | [] => True
  | act :: rest => Computes st (st.perform act) ∧ ComputedActs (st.perform act) rest

theorem computed_acts (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (reads : ArgumentActs acts)
    (ready : ComputedActs st acts) (info : CallInfo σ) (prior : SValuation → Prop) :
    OperandsDetermined st acts info a prior := by
  have all : Computes st (st.applyAll acts) := by
    clear formed reads wf
    induction acts generalizing st with
    | nil => exact Computes.same rfl
    | cons act acts ih => exact ready.1.trans (ih ready.2)
  apply determined_of_new laws wf formed reads
  intro _ _ _ _ _ _ _ _ _ n hn bad fresh
  exact False.elim (fresh (all n hn bad))

end Kernel.DescribeProof.ArgumentReplay
