module

public import Whitefoot.ConcurrencyProof.SerialJoins

/-! # Copy isolation after return and reads before reduction [WAIT-2]

A missing child does not block the interpreter. Its presence follows
from the waiting strand's history. Neither this nor the separation of
the target roots requires that the joining strand is a member.
-/

@[expose] public section


namespace Kernel.JoinCopies

variable {P : Type} {m : Machine P} {st : Strand P} {ids : List StrandId}
  {cells : List Cell} {next : P}

theorem beforeJoin (ok : Lineage.Sound m st) (mode : st.mode = .joining ids cells next)
    (ready : waitingAtJoin m ids = none) (z : StrandId) (hz : z ∈ ids) :
    (∃ child, m.strand? z = some child ∧ child.completed = true) ∧
    ∀ x : CellPart, x.In cells → ∀ i, (copyPlace (z, 0) i).root ≠ (x.cell.redirectBy st.reach.redirect).root := by
  obtain ⟨kids, targets⟩ := ok.joining _ _ _ mode
  obtain ⟨⟨child, found⟩, j, eq⟩ := kids z hz
  constructor
  · have h := List.find?_eq_none.mp ready z hz
    exact ⟨child, found, by simpa [found] using h⟩
  · rintro x ⟨c, at_, _, _, part⟩ i same
    have here : Lineage.Local st.origin x.cell :=
      Lineage.Local.part (c := c.places) (targets c (List.mem_of_getElem? at_)) part
    have sub : z <+: st.origin := here.redirect ok.safe (z, 0) (copyName i) same.symm
    have len := Lineage.lengthLe sub
    rw [eq, List.length_append, List.length_singleton] at len
    omega

open Lineage in
theorem afterReturn {C : Type} [Code C P] {c : C} {env : Env} {last n : Machine P}
    {s z : StrandId} {k : MemberKey} {t : Strand P}
    (state : Lineage.State c env last m) (advance : Advance c env last m n s)
    (parent : m.strand? st.id = some st) (mode : st.mode = .joining ids cells next)
    (other : s ≠ st.id) (listed : z ∈ ids) (tk : Taken m z k)
    (child : m.strand? z = some t) (done : t.completed = true) :
    Protected m n z := by
  obtain ⟨actor, found, live, _⟩ := advance.stepping
  obtain ⟨js, trace, changes, kids, _⟩ := advance.locality
  have owner : Owner m s (m.originOf s) := by
    have o := (state.get found).owner
    rw [foundId found] at o
    simpa only [Machine.originOf, found] using o
  have out : ¬ z <+: m.originOf s := by
    intro sub
    have pre := owner.longest z ⟨_, child⟩ sub
    obtain ⟨w, _, _, _, look, active, _⟩ := state.ancestor (lookupSelf found) live tk
      (by rw [foundId found]; exact pre)
    cases Option.some.inj (look.symm.trans child)
    cases active.symm.trans done
  have old := state.used (x := z) ⟨_, child⟩
  have far : ∀ x ∈ js, ¬ z <+: x := by
    intro x hx sub
    have eq := ((kids x hx).parent owner ⟨_, child⟩ sub).resolve_left
      (fun h => out (chain h owner.under))
    obtain ⟨_, i, first⟩ := (state.get parent).joining _ _ _ mode |>.1 z listed
    obtain ⟨_, j, second⟩ := kids x hx
    have same := (sameEdge (first.symm.trans (eq.trans second))).1
    exact other (owner.unique (same ▸ (state.get parent).owner : Owner m st.id (m.originOf s))
      ⟨_, found⟩ ⟨_, parent⟩)
  exact protectOutside trace changes old out far

/-- A mark may be absent. An operation needs every child's value, even
for a key that only another child stored. -/
def Full (s : Store) (acts : List ActId) (x : CellPart) : Prop :=
  ∀ e f, x.family = .op e f → ∀ a ∈ acts, ∃ w, s.get? (x.copy a) = some (.owned w)

def values (s : Store) (x : CellPart) (a : ActId) : Option Owned :=
  match s.get? (x.copy a) with
  | some (.owned v) => some v
  | _ => none

private theorem count {s : Store} {x : CellPart} {acts : List ActId}
    (all : ∀ a ∈ acts, ∃ w, s.get? (x.copy a) = some (.owned w)) :
    (acts.filterMap (values s x)).length = acts.length := by
  induction acts with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨v, got⟩ := all a List.mem_cons_self
    have val : values s x a = some v := by simp [values, got]
    simp [val, ih (fun b hb => all b (List.mem_cons_of_mem a hb))]

private theorem different {s : StrandId} {hs : List ObjId} {p : Place} {w : Held}
    (h : lifecycleWrite m s hs p w = .error "a member's copy holds no value") : False := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
  · exact (by decide +kernel : whyWriteUndefined ≠ "a member's copy holds no value") (Except.error.inj h)

theorem noCopyStop {r : StrandReach} {acts : List ActId} {s : StrandId} :
    ∀ (xs : List CellPart) (u : Machine P), (∀ x ∈ xs, Full u.store acts x) →
      (∀ x ∈ xs, ∀ a ∈ acts, ∀ i, (copyPlace a i).root ≠ (x.cell.redirectBy r.redirect).root) →
      reduceParts u s r acts xs ≠ .error "a member's copy holds no value"
  | [], _, _, _, h => by cases h
  | x :: xs, u, full, apart, h => by
    unfold reduceParts at h
    split at h
    · rename_i v ok
      refine noCopyStop xs v ?_ (fun t ht => apart t (List.mem_cons_of_mem _ ht)) h
      intro t ht e f fam a ha
      have same := (SerialJoins.changed_cell ok).roots _ (apart x List.mem_cons_self a ha t.index)
      rw [FrameStep.get?_of_root (q := t.copy a) same]
      exact full t (List.mem_cons_of_mem _ ht) e f fam a ha
    · rename_i bad
      cases h
      unfold reduceCell at bad
      dsimp only at bad
      split at bad
      · rename_i e f fam
        split at bad
        · split at bad
          · rename_i short
            exact (bne_iff_ne.mp short) (count (full x List.mem_cons_self e f fam))
          · exact different bad
        · exact (by decide +kernel : "a reduced cell that holds no value" ≠ "a member's copy holds no value")
            (Except.error.inj bad)
      · split at bad
        · exact different bad
        · cases bad

/-- Apply to the current join before it has a successor. This covers a
context's outer join and a member's join with inherited redirections. -/
theorem noMissingCopy (ok : Lineage.Sound m st) (mode : st.mode = .joining ids cells next)
    (ready : waitingAtJoin m ids = none)
    (copies : ∀ z ∈ ids, ∀ t, m.strand? z = some t → t.completed = true →
      ∀ x : CellPart, x.In cells → Full m.store [(z, 0)] x) :
    reduceCells (m.emit st.id (ids.map EvKind.join)) st.id st.reach
      (ids.map fun z => (z, 0)) 0 cells ≠ .error "a member's copy holds no value" := by
  unfold reduceCells
  apply noCopyStop
  · rw [FrameStep.emit_store, FrameStep.emit_store]
    intro x hx e f op a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    obtain ⟨t, found, done⟩ := (beforeJoin ok mode ready z hz).1
    rw [FrameStep.emit_store]
    exact copies z hz t found done x (joinedParts_in hx) e f op _ List.mem_cons_self
  · intro x hx a ha i
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact (beforeJoin ok mode ready z hz).2 x (joinedParts_in hx) i

end Kernel.JoinCopies
