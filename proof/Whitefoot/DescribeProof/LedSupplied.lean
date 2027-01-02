module

public import Whitefoot.DescribeProof.RootTypes.Writes
public import Whitefoot.DescribeProof.LedCuts
public import Whitefoot.DescribeProof.OffsetMade

/-!
# Offset names supplied by the source walk (#2191)

A place's own steps supply every offset on its path, including those
after a range. A move supplies its value before the consumption.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof.RootTypes FormsProof StateProof.Extend

variable {σ : StateSetting} {rd : ActReads σ} {name i : String} {acts : List (Act σ)}

/-- The producer is a value action. A version stem of a write does
not count, even when it has the same spelling. -/
def Supplied (acts : List (Act σ)) (i : String) : Prop :=
  ∃ a ∈ acts, atomResult a = some i

theorem Supplied.left (h : Supplied acts i) (more : List (Act σ)) : Supplied (acts ++ more) i := by
  obtain ⟨a, mem, out⟩ := h
  exact ⟨a, List.mem_append_left _ mem, out⟩

theorem Supplied.right (h : Supplied acts i) (more : List (Act σ)) : Supplied (more ++ acts) i := by
  obtain ⟨a, mem, out⟩ := h
  exact ⟨a, List.mem_append_right _ mem, out⟩

theorem supplied_atom {fuel : Nat} {a : Tree} (made : atomActs rd name fuel a = some (acts, i)) :
    i = name ∧ Supplied acts i := by
  by_cases move : ∃ w pl, a.kids = [.leaf w, pl]
  · obtain ⟨w, pl, kids⟩ := move
    cases fuel with
    | zero => unfold atomActs at made; cases made
    | succ fuel =>
      unfold atomActs at made
      rw [kids] at made
      dsimp only at made
      split at made
      · obtain ⟨_, _, made⟩ := Option.map_eq_some_iff.1 made
        cases made
        exact ⟨rfl, _, List.mem_cons_self, rfl⟩
      obtain ⟨⟨as, q⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
      dsimp only at made
      split at made
      · split at made
        · cases made
          exact ⟨rfl, _, List.mem_append_right _ List.mem_cons_self, rfl⟩
        · cases made
      · cases made
  obtain ⟨same, pre, giver, eq, out⟩ := atom_named made (fun w pl h => move ⟨w, pl, h⟩)
  change acts = pre ++ [giver] at eq
  exact ⟨same, giver, by rw [eq]; exact List.mem_append_right _ List.mem_cons_self, out⟩

def OffsetName (i : String) : Prop := ∃ stem : String, ∃ j : Nat, i = stem ++ toString j

theorem supplied_steps : ∀ (fuel j : Nat) (steps : List Tree) (as : List (Act σ)) (path : SPath),
    stepsActs rd name fuel j steps = some (as, path) → ∀ i ∈ path.subscripts, Supplied as i ∧ OffsetName i
  | 0, _, _, _, _, h => by unfold stepsActs at h; cases h
  | fuel + 1, _, [], _, _, h => by unfold stepsActs at h; cases h; simp [SPath.subscripts]
  | fuel + 1, j, s :: rest, as, path, h => by
    unfold stepsActs at h
    split at h
    · split at h
      · split at h
        · cases h
        split at h
        · next first x later tail atom steps =>
          cases h
          intro i inside
          change i ∈ x :: tail.subscripts at inside
          rcases List.mem_cons.1 inside with rfl | mem
          · obtain ⟨eq, out⟩ := supplied_atom atom
            exact ⟨out.left _, s!"{name} offset ", j, eq⟩
          · obtain ⟨out, tag⟩ := supplied_steps fuel _ _ _ _ steps i mem
            exact ⟨out.right _, tag⟩
        · cases h
      · split at h
        · cases h
        · cases h
        · next step notIndex _ =>
          obtain ⟨⟨_, _⟩, steps, eq⟩ := Option.map_eq_some_iff.1 h
          cases eq
          have later := supplied_steps fuel _ _ _ _ steps
          cases step with
          | index x => exact False.elim (notIndex x rfl)
          | field _ | payload _ _ => exact later
    · cases h

theorem supplied_place {fuel : Nat} {p : Tree} {q : PlaceAt}
    (made : placeActs rd name fuel p = some (acts, q)) :
    ∀ i ∈ q.path.subscripts, Supplied acts i ∧ OffsetName i := by
  cases fuel with
  | zero => unfold placeActs at made; cases made
  | succ fuel =>
    unfold placeActs at made
    split at made
    · next x steps _ =>
      obtain ⟨r, _, made⟩ := Option.bind_eq_some_iff.1 made
      dsimp only at made
      split at made
      · obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
        obtain ⟨⟨_, _⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
        obtain ⟨⟨_, _⟩, hs, made⟩ := Option.bind_eq_some_iff.1 made
        cases made
        intro i mem
        obtain ⟨out, tag⟩ := supplied_steps _ _ _ _ _ hs i mem
        exact ⟨out.right _, tag⟩
      · cases steps with
        | nil => cases made; simp [SPath.subscripts]
        | cons s rest =>
          dsimp only at made
          split at made
          · obtain ⟨⟨_, _⟩, hs, eq⟩ := Option.map_eq_some_iff.1 made
            cases eq
            intro i mem
            obtain ⟨⟨a, inside, out⟩, tag⟩ := supplied_steps _ _ _ _ _ hs i mem
            exact ⟨⟨a, List.mem_cons_of_mem _ inside, out⟩, tag⟩
          · obtain ⟨⟨_, _⟩, hs, eq⟩ := Option.map_eq_some_iff.1 made
            cases eq
            exact supplied_steps _ _ _ _ _ hs
    · cases made

theorem producer (laws : StateLaws σ) {a : Act σ} {st : State σ} (wf : WF st)
    (formed : a.formedIn st = true) (out : atomResult a = some i) :
    a.gives i = true ∧ ∃ t, valueTy (st.perform a) i = some t := by
  cases a with
  | form x r path ty extent =>
    cases extent with
    | some _ => cases out
    | none =>
      cases out
      exact ⟨by simp [Act.gives], _, value_form formed⟩
  | read =>
    cases out
    obtain ⟨_, _, _, _, ty⟩ := value_read laws wf formed
    exact ⟨by simp [Act.gives], _, ty⟩
  | readThrough =>
    cases out
    obtain ⟨_, _, ty⟩ := value_readThrough laws wf formed
    exact ⟨by simp [Act.gives], _, ty⟩
  | lit =>
    cases out
    exact ⟨by simp [Act.gives], _, value_lit formed⟩
  | measureAt =>
    cases out
    exact ⟨by simp [Act.gives], _, value_measureAt laws wf formed⟩
  | measureThrough =>
    cases out
    exact ⟨by simp [Act.gives], _, value_measureThrough laws wf formed⟩
  | lengthOf =>
    cases out
    exact ⟨by simp [Act.gives], _, value_lengthOf laws wf formed⟩
  | refPart =>
    cases out
    exact ⟨by simp [Act.gives], _, value_refPart formed⟩
  | formRange =>
    cases out
    exact ⟨by simp [Act.gives], _, value_formRange formed⟩
  | slice =>
    cases out
    exact ⟨by simp [Act.gives], _, value_slice formed⟩
  | entries =>
    cases out
    exact ⟨by simp [Act.gives], _, value_entries formed⟩
  | _ => cases out

theorem Supplied.made (supplied : Supplied acts i) (laws : StateLaws σ) {st : State σ}
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true) : OffsetMade st acts i := by
  obtain ⟨a, mem, out⟩ := supplied
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem mem
  rw [actsFormed_append, Bool.and_eq_true, State.actsFormed, Bool.and_eq_true] at formed
  refine ⟨pre, a, rest, rfl, ?_⟩
  rw [State.applyAll_append]
  exact producer laws (wellFormed_iff.1 (acts_wellFormed laws well formed.1)) formed.2.1 out

/-- A later producer would have to choose a fresh name. Hence an
offset already resolved at this cut was produced in the taken prefix. -/
theorem Supplied.before {done future : List (Act σ)} (supplied : Supplied (done ++ future) i)
    (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    (formed : st.actsFormed (done ++ future) = true) {v : SValuation} {z : Int}
    (value : offsetAt (st.applyAll done) v i = some z) : Supplied done i := by
  obtain ⟨a, mem, out⟩ := supplied
  rw [actsFormed_append, Bool.and_eq_true] at formed
  rcases List.mem_append.1 mem with past | later
  · exact ⟨a, past, out⟩
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem later
  have next := formed.2
  rw [actsFormed_append, Bool.and_eq_true, State.actsFormed, Bool.and_eq_true] at next
  have wf := acts_wellFormed laws well formed.1
  have known := (keepsNames_acts laws pre wf next.1).known (known_offset value)
  have gives := (producer laws (wellFormed_iff.1 (acts_wellFormed laws wf next.1)) next.2.1 out).1
  exact False.elim (fresh_unknown (gives_fresh next.2.1 gives (by
    rintro _ _ _ rfl
    cases out)) known)

/-- The place walker need not reconstruct the producing actions. -/
theorem OffsetMade.of_place {fuel : Nat} {p : Tree} {q : PlaceAt}
    (made : placeActs rd name fuel p = some (acts, q)) (laws : StateLaws σ) {st : State σ}
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true) :
    ∀ i ∈ q.path.subscripts, OffsetMade st acts i :=
  fun i mem => (supplied_place made i mem).1.made laws well formed

end Kernel.LedAlike
