module

public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.StateProof.Identities

/-!
# What a run knows of its operations [OP-17, STATE-1]

A run along an edge computes each operation at its operands' values. Where it
comes to the operation's act, each operand's name stands for a value, and after
the act the operation's name stands for the value the row gives at them
(`RowRan`). Later acts keep what the nodes of a state hold, so what the run knows
of its operations can be said of the valuations it admits at the end
(`RowsRan`), and a valuation it admits on the way is one of those with the same
contents (`acts_on`, `acts_from`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open StateProof StateProof.Identities

variable {σ : StateSetting} {st : State σ}

/-- What a run knows of an operation it made: the values of its operands under `v`, and
of its result under `w`. -/
def RowRan (st : State σ) (act : Act σ) (v w : SValuation) : Prop :=
  ∀ name r args ty, act = .row name r args ty → ∃ ws z, args.length = ws.length ∧
    (∀ x u, (x, u) ∈ args.zip ws → OperandHolds σ st v x (.owned u)) ∧ σ.apply r ws = some z ∧
      contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some (.owned z)

/-- It knows that of each operation of an edge, by a valuation it admits at the end. -/
def RowsRan (st : State σ) (acts : List (Act σ)) (w : SValuation) : Prop :=
  ∀ pre act post, acts = pre ++ act :: post → RowRan (st.applyAll pre) act w w

/-- An act that is no operation. -/
def plainAct : Act σ → Bool
  | .row .. => false
  | _ => true

def RowFree (acts : List (Act σ)) : Prop := ∀ a ∈ acts, plainAct a = true

theorem rowFree_append {xs ys : List (Act σ)} (h : RowFree xs) (h' : RowFree ys) : RowFree (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem rowFree_one {a : Act σ} (h : plainAct a = true) : RowFree [a] := fun b mem => by
  rw [List.mem_singleton.1 mem]
  exact h

theorem rowFree_argument {acts : List (Act σ)} (h : Formed.ArgumentActs acts) : RowFree acts := fun a mem => by
  have is := h a mem
  cases a <;> first
    | rfl
    | cases is

theorem place_rowFree {rd : ActReads σ} {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
    (h : placeActs rd name fuel p = some (acts, q)) : RowFree acts :=
  rowFree_argument ((Formed.argument_walks rd fuel).place name p _ h)

theorem atom_rowFree {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (h : atomActs rd name fuel a = some (acts, x)) : RowFree acts :=
  rowFree_argument ((Formed.argument_walks rd fuel).atom name a _ h)

theorem RowFree.ran {acts : List (Act σ)} (h : RowFree acts) (st : State σ) (w : SValuation) : RowsRan st acts w := by
  intro pre act post eq name r args ty is
  have plain := h act (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)
  rw [is] at plain
  cases plain

theorem content_of_keeps {v w : SValuation} (keeps : KeepsInputs st v w) {x : String} {h : Held}
    (content : contentIn (evalAll σ v st) x = some h) : contentIn (evalAll σ w st) x = some h := by
  obtain ⟨n, mem, rfl⟩ := node_of_content content
  rw [← keeps n mem]
  exact content

/-- Another valuation with the same contents knows it too. -/
theorem RowRan.kept {act : Act σ} {v w v' w' : SValuation} (h : RowRan st act v w) (before : KeepsInputs st v v')
    (after : KeepsInputs (st.perform act) w w') : RowRan st act v' w' := by
  intro name r args ty is
  obtain ⟨ws, z, count, operands, applied, holds⟩ := h name r args ty is
  exact ⟨ws, z, count, fun x u mem => ⟨content_of_keeps before (operands x u mem).1, (operands x u mem).2⟩, applied,
    content_of_keeps after holds⟩

theorem RowsRan.tail {act : Act σ} {acts : List (Act σ)} {w : SValuation} (h : RowsRan st (act :: acts) w) :
    RowsRan (st.perform act) acts w := fun pre one post eq => h (act :: pre) one post (congrArg (List.cons act) eq)

theorem RowsRan.append {xs ys : List (Act σ)} {w : SValuation} (first : RowsRan st xs w)
    (second : RowsRan (st.applyAll xs) ys w) : RowsRan st (xs ++ ys) w := by
  induction xs generalizing st with
  | nil => exact second
  | cons x xs ih =>
    intro pre act post eq
    cases pre with
    | nil =>
      rw [← (List.cons.inj eq).1]
      exact first [] x xs rfl
    | cons p pre =>
      obtain ⟨same, rest⟩ := List.cons.inj eq
      subst same
      exact ih first.tail second pre act post rest

/-- What is known of the operations of some acts is known of those before the last of them. -/
theorem RowsRan.first {xs ys : List (Act σ)} {w : SValuation} (h : RowsRan st (xs ++ ys) w) : RowsRan st xs w :=
  fun pre act post eq => h pre act (post ++ ys) (by rw [eq, List.append_assoc, List.cons_append])

/-- What is known of the operations at the end of some acts is known where a valuation
has the same contents there. -/
theorem RowsRan.kept (laws : StateLaws σ) {acts : List (Act σ)} {w w' : SValuation} (h : RowsRan st acts w)
    (wf : st.WellFormed = true) (formed : st.actsFormed acts = true) (keeps : KeepsInputs (st.applyAll acts) w w') :
    RowsRan st acts w' := by
  intro pre act post eq
  subst eq
  rw [FormsProof.actsFormed_append] at formed
  obtain ⟨early, late⟩ := Bool.and_eq_true_iff.1 formed
  have wf' := (acts_ok laws pre st wf early).2
  simp only [State.actsFormed, Bool.and_eq_true] at late
  obtain ⟨sub, wf''⟩ := perform_ok laws wf' late.1
  obtain ⟨rest, last⟩ := acts_ok laws post _ wf'' late.2
  have there : st.applyAll (pre ++ act :: post) = ((st.applyAll pre).perform act).applyAll post :=
    State.applyAll_append st pre (act :: post)
  rw [there] at keeps
  have after := keeps_down wf'' last rest keeps
  exact (h pre act post rfl).kept (keeps_down wf' wf'' sub after) after

/-- A valuation a run admits after some acts has the contents of one it admits before. -/
theorem acts_from (laws : StateLaws σ) {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) : st.WellFormed = true → st.actsFormed acts = true →
      ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
        ∃ v, prior v ∧ CoversUnder σ st a v ∧ KeepsInputs st v w := by
  induction taken with
  | nil st a prior => exact fun _ _ w holds covers => ⟨w, holds, covers, keeps_refl st w⟩
  | cons st act acts a a' a'' prior out _ _ ih =>
    intro wf formed w holds covers
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, wf'⟩ := perform_ok laws wf formed.1
    obtain ⟨u, from_, _, keeps⟩ := ih wf' formed.2 w holds covers
    obtain ⟨v, holds, covers, first⟩ := FormsProof.fromAct_keeps from_
    exact ⟨v, holds, covers, keeps_trans first (keeps_down wf wf' sub keeps)⟩
  | known st act acts a a' a'' prior x h out _ _ _ ih =>
    intro wf formed w holds covers
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, wf'⟩ := perform_ok laws wf formed.1
    obtain ⟨u, from_, _, keeps⟩ := ih wf' formed.2 w holds covers
    obtain ⟨v, holds, covers, first⟩ := FormsProof.fromAct_keeps from_.1
    exact ⟨v, holds, covers, keeps_trans first (keeps_down wf wf' sub keeps)⟩

/-- And one it admits before has the contents of one it admits after. -/
theorem acts_on (laws : StateLaws σ) {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) : st.WellFormed = true → st.actsFormed acts = true →
      ∀ v, prior v → CoversUnder σ st a v →
        ∃ w, out w ∧ CoversUnder σ (st.applyAll acts) b w ∧ KeepsInputs st v w := by
  induction taken with
  | nil st a prior => exact fun _ _ v holds covers => ⟨v, holds, covers, keeps_refl st v⟩
  | cons st act acts a a' a'' prior out here _ ih =>
    intro wf formed v holds covers
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, wf'⟩ := perform_ok laws wf formed.1
    obtain ⟨batch, fresh, one⟩ := here v holds covers
    obtain ⟨u, covered, output⟩ := FormsProof.act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
    obtain ⟨w, last, covers', keeps⟩ := ih wf' formed.2 u ⟨v, batch, holds, covers, fresh, one, output⟩ covered
    have first : KeepsInputs st v u := fun n mem => by
      rw [← output.1 n mem, evalAll_supply v st batch fresh]
    exact ⟨w, last, covers', keeps_trans first (keeps_down wf wf' sub keeps)⟩
  | known st act acts a a' a'' prior x h out isVal here _ ih =>
    intro wf formed v holds covers
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, wf'⟩ := perform_ok laws wf formed.1
    obtain ⟨batch, fresh, one, content⟩ := here v holds covers
    obtain ⟨u, covered, output⟩ := FormsProof.act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
    obtain ⟨w, last, covers', keeps⟩ := ih wf' formed.2 u
      ⟨⟨v, batch, holds, covers, fresh, one, output⟩, (output.2 x isVal).symm.trans content⟩ covered
    have first : KeepsInputs st v u := fun n mem => by
      rw [← output.1 n mem, evalAll_supply v st batch fresh]
    exact ⟨w, last, covers', keeps_trans first (keeps_down wf wf' sub keeps)⟩

/-! ## The expressions without an operation -/

/-- The acts of an exchange of two places make no operation. -/
theorem exchange_rowFree {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {ck : List Tree} {acts : List (Act σ)} (kids : e.kids = [.node "call" ck])
    (target : resolveCall prm src (.node "call" ck) = .exchange)
    (gives : exprActs prm sp src rd truth fuel name e = some (acts, x)) : RowFree acts := by
  have place : ∀ nm p, Formed.Gives (placeActs rd nm fuel p) fun y => RowFree y.1 := fun nm p y made =>
    rowFree_argument ((Formed.argument_walks rd fuel).place nm p y made)
  have reading : ∀ (q : PlaceAt) nm, Formed.Gives (q.reading (σ := σ) nm) fun a => plainAct a = true := by
    intro q nm
    unfold PlaceAt.reading
    split
    · exact Formed.gives_some rfl
    · exact Formed.gives_map (Formed.gives_any _) fun _ _ => rfl
  have writing : ∀ (q : PlaceAt) v ver, Formed.Gives (q.writing (σ := σ) v ver) fun a => plainAct a = true := by
    intro q v ver
    unfold PlaceAt.writing
    split
    · exact Formed.gives_some rfl
    · exact Formed.gives_map (Formed.gives_any _) fun _ _ => rfl
  have exchanged : ∀ p q, Formed.Gives (exchangeActs rd fuel name p q) fun y => RowFree y.1 := by
    intro p q
    unfold exchangeActs
    refine Formed.gives_bind (place _ _) fun ⟨_, _⟩ ha => ?_
    refine Formed.gives_bind (place _ _) fun ⟨_, _⟩ hb => ?_
    refine Formed.gives_bind (Formed.gives_any _) fun _ _ => ?_
    refine Formed.gives_bind (reading _ _) fun _ h1 => ?_
    refine Formed.gives_bind (reading _ _) fun _ h2 => ?_
    refine Formed.gives_bind (writing _ _ _) fun _ h3 => ?_
    refine Formed.gives_bind (writing _ _ _) fun _ h4 => ?_
    exact Formed.gives_some (rowFree_append (rowFree_append ha hb)
      (rowFree_append (rowFree_one h1) (rowFree_append (rowFree_one h2) (rowFree_append (rowFree_one h3)
        (rowFree_append (rowFree_one h4) (rowFree_one rfl))))))
  unfold exprActs at gives
  dsimp only at gives
  split at gives
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next ck' is =>
    have same : ck' = ck := by
      rw [kids] at is
      cases is
      rfl
    rw [same, target] at gives
    have gives : (exchangedPlaces ck).bind (fun (p, q) => exchangeActs rd fuel name p q) = some (acts, x) := gives
    obtain ⟨⟨p, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
    exact exchanged p q _ gives
  · cases gives

end DescribeProof
end Kernel
