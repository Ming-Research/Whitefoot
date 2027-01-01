module

public import Whitefoot.Rows
public import Whitefoot.PremiseFormsProof

/-! # Direct projection through a frozen handle [SHARE-3] -/

@[expose] public section

namespace Kernel.FrozenField

variable {P : Type} {p : KeyedPlace} {field : Option Nat}
  {k : KeyedPlace → Row P} {r : StrandReach} {s out : Store}
  {prior es : List RowEvent} {ctl : Control P}

def access (r : StrandReach) (p : KeyedPlace) : Access :=
  { kind := .read, place := p.place.redirectBy r.redirect }

/-- Keep the exact evaluation of the suffix, including its initial event
prefix and its inherited dependencies. No later read supplies the handle. -/
theorem executed (run : execRow r (withField true field p k) s prior = .ok out es ctl) :
    ∃ o, (access r p).defined s r.holding = true ∧
      s.get? (access r p).place = some (.owned (.handle o)) ∧
      execRow r (k ⟨⟨.frozen o, []⟩, p.keys⟩) s
        (prior ++ [.access (access r p) none]) = .ok out es ctl := by
  simp only [withField, ↓reduceIte] at run
  rw [execRow] at run
  cases hd : (access r p).defined s r.holding <;>
    cases hv : s.get? (access r p).place <;>
    simp only [access] at hd hv <;> simp only [hd, hv, reduceCtorEq] at run
  rename_i h
  cases h with
  | owned v =>
    cases v <;> try cases run
    exact ⟨_, rfl, rfl, run⟩
  | ref => cases run
  | range => cases run

/-- A handle read from a binding or held state, or through an already
selected frozen object. Locality is needed only in the first case. -/
def Origin (s : Store) (st : Strand P) (f : Frame P) (reads : List Access) (q : Place) : Prop :=
  (LocalTo [s] f.act st.reach.redirect q ∧
    ((∃ a n, q.root = .binding a n) ∨ ∃ t, q.root = .state t ∧ t ∈ st.reach.holding)) ∨
  ∃ t, q.root = .frozen t ∧ SelectsHandle s st f (ReadIn reads) t

theorem selected {st : Strand P} {f : Frame P} {o : ObjId} {later : List Access}
    (got : s.get? (access st.reach p).place = some (.owned (.handle o)))
    (from_ : Origin s st f (RowEvent.accesses prior)
      (access st.reach p).place) :
    SelectsHandle s st f (ReadIn
      (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)) o := by
  have read : ReadIn (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)
      (access st.reach p).place := by
    apply List.mem_append_left
    simp [RowEvent.accesses, access]
  rcases from_ with ⟨loc, root⟩ | ⟨t, root, earlier⟩
  · exact .selected read loc got List.mem_cons_self root
  · refine .frozen (SelectsHandle.mono ?_ earlier) read root got List.mem_cons_self
    intro q hq
    apply List.mem_append_left
    unfold RowEvent.accesses
    rw [List.filterMap_append]
    exact List.mem_append_left _ hq

/-- At a row cut, only the handle cell has to agree with the initial
store. The suffix may read other cells written earlier in this row. -/
theorem atCut {m : Machine P} {st : Strand P} {f : Frame P}
    (run : execRow st.reach (withField true field p k) s prior = .ok out es ctl)
    (same : m.store.get? (access st.reach p).place = s.get? (access st.reach p).place)
    (source : Origin m.store st f (RowEvent.accesses prior) (access st.reach p).place) :
    ∃ o, s.get? (access st.reach p).place = some (.owned (.handle o)) ∧
      execRow st.reach (k ⟨⟨.frozen o, []⟩, p.keys⟩) s
        (prior ++ [.access (access st.reach p) none]) = .ok out es ctl ∧
      ∀ later, SelectsHandle m.store st f (ReadIn
        (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)) o := by
  obtain ⟨o, _, got, suffix⟩ := executed run
  exact ⟨o, got, suffix, fun _ => selected (p := p) (same.trans got) source⟩

/-- The projection in the common place walker, before any suffix step. -/
theorem stepsAtCut {m : Machine P} {st : Strand P} {f : Frame P}
    {prm : RowParams} {src : Source} {a : ActId} {scope : List (String × String)}
    {fuel : Nat} {step : Tree} {rest : List Tree} {dot name : Tok}
    (shape : step.kids = [.leaf dot, .leaf name])
    (cell : prm.throughFrozen src step = true)
    (run : execRow st.reach (withSteps prm src a scope (fuel + 1) p (step :: rest) k) s prior =
      .ok out es ctl)
    (same : m.store.get? (access st.reach p).place = s.get? (access st.reach p).place)
    (source : Origin m.store st f (RowEvent.accesses prior) (access st.reach p).place) :
    ∃ o, s.get? (access st.reach p).place = some (.owned (.handle o)) ∧
      execRow st.reach (withSteps prm src a scope fuel ⟨⟨.frozen o, []⟩, p.keys⟩ rest k) s
        (prior ++ [.access (access st.reach p) none]) = .ok out es ctl ∧
      ∀ later, SelectsHandle m.store st f (ReadIn
        (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)) o := by
  simp only [withSteps, shape, cell] at run
  exact atCut run same source

#print axioms stepsAtCut
#print axioms atCut

#print axioms executed
#print axioms selected

end Kernel.FrozenField
