import Fixtures.ElementCells
import Whitefoot.ConcurrencyProof.SerialJoins

namespace Probe.JoinProbe
open Kernel Probe Probe.ElementCells Probe.Concurrency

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
    (state : State c env last m) (advance : Advance c env last m n s)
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
  intro a pre
  constructor
  · rcases changes a with same | eq | joined | ⟨len, fresh⟩
    · exact same
    · exact (out (eq ▸ pre)).elim
    · exact (far _ joined pre).elim
    · obtain ⟨i, eq⟩ := fresh.child
      rw [eq] at pre
      rcases lastChild pre with sub | rfl
      · exact (out sub).elim
      · exact (old.excludes fresh (by rw [eq]; exact self _)).elim
  · intro e he acc eq name
    have ok := trace.kind he fun _ _ _ h => by rw [eq] at h; cases h
    rw [eq] at ok
    change Allowed _ _ acc.place at ok
    rcases ok with here | ⟨x, hx, there⟩
    · exact here.apart pre out name
    · exact there.apart pre (far x hx) name

def Full (s : Store) (acts : List ActId) (x : CellPart) : Prop :=
  ∀ e f, x.family = .op e f → ∀ a ∈ acts, ∃ w, s.get? (x.copy a) = some (.owned w)

theorem alone {C : Type} [Code C P] {c : C} {env : Env} {T : Place → Owned → Prop}
    {b : MemberSite P} {z : StrandId} {k : MemberKey}
    (contrib : b.Contributions c env T) (here : (z,k) ∈ b.start.members) (fresh : (z,k) ∉ b.before.members)
    (run : StepsAlone c env.solo z (fun _ => True) b.start m)
    (found : m.strand? z = some st) (done : st.completed = true) (x : CellPart) (hx : x.In b.cells) :
    Full m.store [(z,0)] x := by
  obtain ⟨initial, starts, vary⟩ := contrib z k here fresh
  obtain ⟨_, _, _, _, _, _, _, _, _, _, last⟩ := vary _ _ starts starts m run
  have h := last st found done x hx
  dsimp only at h
  intro e f op a ha
  obtain rfl := List.mem_singleton.mp ha
  rw [initial x hx, op] at h
  obtain ⟨d, _, eq, _⟩ := h
  exact ⟨f e d, eq⟩

def values (s : Store) (x : CellPart) (a : ActId) : Option Owned :=
  match s.get? (x.copy a) with
  | some (.owned v) => some v
  | _ => none

theorem count {s : Store} {x : CellPart} {acts : List ActId}
    (all : ∀ a ∈ acts, ∃ w, s.get? (x.copy a) = some (.owned w)) :
    (acts.filterMap (values s x)).length = acts.length := by
  induction acts with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨v, got⟩ := all a List.mem_cons_self
    have val : values s x a = some v := by simp [values, got]
    simp [val, ih (fun b hb => all b (List.mem_cons_of_mem a hb))]

theorem different {s : StrandId} {hs : List ObjId} {p : Place} {w : Held}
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

def trial := histogram (arr [5,6]) [(0,1),(1,2)]
def fault (u : Machine Pt) (root : Root) : Option String :=
  match stepStrand trial takeAll { u with store := u.store.setRoot root none } [] with
  | .stop (.stuck why) => some why
  | _ => none

#guard (after trial [[],[],[0]]).any fun u =>
  waitingAtJoin u [[0],[1]] == some [1] && waitingAtJoin u [[0],[9]] == none && (u.strand? [9]).isNone

#guard (after trial [[],[],[0],[1]]).any fun u =>
  let root := (copyPlace ([0],0) 0).root
  waitingAtJoin u [[0],[1]] == none &&
  u.store.get? ⟨root,[1,0]⟩ == some (.owned (u8 0)) &&
  fault u root == some "a member's copy holds no value" &&
  fault u (v ([],0) "h").root == some "a reduced cell that holds no value" &&
  (stepBy trial takeAll u []).any fun t => t.store.get? (v ([],0) "h") == some (.owned (arr [6,8]))

def inner := nested (fun h => [family h]) (fun h => [family h]) fun k => [k]
#guard (after inner [[],[],[0],[0,0],[0]]).any fun u =>
  u.store.get? ⟨(copyPlace ([0],0) 0).root,[0,0]⟩ == some (.owned (u8 1)) &&
  u.store.get? (v ([],0) "h") == some (.owned (arr [5,6,7]))

def mark := marks [some (u8 5),some (u8 6)] (u8 7) [0,1]
#guard (after mark [[],[],[0],[1]]).any fun u =>
  (u.store.get? ⟨(copyPlace ([0],0) 0).root,[1,0]⟩).isNone &&
  (stepBy mark takeAll u []).any fun t => t.store.get? (v ([],0) "h") == some (.owned (arr [7,7]))

end Probe.JoinProbe
