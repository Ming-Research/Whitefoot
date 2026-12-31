module

public import Whitefoot.DescribeProof.Expressions.RunParts
public import Whitefoot.DescribeProof.Forms.NamesKept
public import Whitefoot.DescribeProof.RootTypes.Values
public import Whitefoot.DescribeProof.Expressions.PlaceRows

/-!
# The names a run's place is read by (part L8, #2200)

The act that forms a run uses the place of its base after the acts of both endpoints. The
reference that place is reached through and its first offset were given names by the
base's own acts (`base_names`, `made_names`), and an act formed in a state gives only
names the state does not know (`gives_fresh`). So no act of an endpoint gives one of them
again (`form_apart`), and where the walk stopped at the first offset the place is judged
as it was there (`UndefinedBefore`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

/-! ## A name is given once -/

/-- The name of the value an act of an evaluation makes. -/
def mainName : Act σ → Option String
  | .lit x .. | .read x .. | .readThrough x .. | .row x .. | .construct x .. | .measureThrough x ..
  | .measureAt x .. | .lengthOf x .. | .own x .. | .refPart x .. | .formRange x .. | .slice x .. => some x
  | .form x _ _ _ none | .entries x .. => some x
  | _ => none

theorem main_gives {act : Act σ} {x : String} (main : mainName act = some x) : act.gives x = true := by
  unfold mainName at main
  split at main <;> cases main <;> simp [Act.gives]

/-- The name an act formed in a state has given has a type there. -/
theorem main_typed (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ} {x : String}
    (main : mainName act = some x) (formed : act.formedIn st = true) :
    ∃ ty, RootTypes.valueTy (st.perform act) x = some ty := by
  have w := wellFormed_iff.1 wf
  cases act with
  | lit name v ty =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_lit formed⟩
  | read name root path =>
    have main : some name = some x := main
    cases main
    obtain ⟨_, _, _, _, value⟩ := RootTypes.value_read laws w formed
    exact ⟨_, value⟩
  | readThrough name ref path =>
    have main : some name = some x := main
    cases main
    obtain ⟨_, _, value⟩ := RootTypes.value_readThrough laws w formed
    exact ⟨_, value⟩
  | row name r args ty =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_row laws w formed⟩
  | construct name tag fields ty =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_construct formed⟩
  | measureThrough name ref path m =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_measureThrough laws w formed⟩
  | measureAt name root path m =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_measureAt laws w formed⟩
  | lengthOf name ref =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_lengthOf laws w formed⟩
  | own name ty =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_own formed⟩
  | refPart name ref path ty =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_refPart formed⟩
  | formRange name len root path ty sel e =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_formRange formed⟩
  | slice name len ref mode lo hi ty e =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_slice formed⟩
  | entries name len map set ty e =>
    have main : some name = some x := main
    cases main
    exact ⟨_, RootTypes.value_entries formed⟩
  | form name root path ty extent =>
    cases extent with
    | none =>
      have main : some name = some x := main
      cases main
      exact ⟨_, RootTypes.value_form formed⟩
    | some _ => cases main
  | _ => cases main

/-- So the state knows it. -/
theorem main_known (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ} {x : String}
    (main : mainName act = some x) (formed : act.formedIn st = true) : Known (st.perform act) x := by
  obtain ⟨_, typed⟩ := main_typed laws wf main formed
  exact RootTypes.known_of_ty typed

/-- No act gives a name the state it is formed in knows. -/
theorem gives_fresh {st : State σ} {act : Act σ} (formed : act.formedIn st = true)
    {n : String} (gives : act.gives n = true) : ¬ Known st n := by
  cases act with
  | through => cases gives
  | branch => cases gives
  | arm => cases gives
  | binder => cases gives
  | leave => cases gives
  | formRange name len root path ty sel e =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨⟨one, two⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
    simp only [Act.gives, Bool.or_eq_true, beq_iff_eq] at gives
    rcases gives with rfl | rfl
    · exact fresh_unknown one
    · exact fresh_unknown two
  | slice name len ref mode lo hi ty e =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨one, two⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
    simp only [Act.gives, Bool.or_eq_true, beq_iff_eq] at gives
    rcases gives with rfl | rfl
    · exact fresh_unknown one
    · exact fresh_unknown two
  | entries name len map set ty e =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨one, two⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
    simp only [Act.gives, Bool.or_eq_true, beq_iff_eq] at gives
    rcases gives with rfl | rfl
    · exact fresh_unknown one
    · exact fresh_unknown two
  | _ =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    simp only [Act.gives, beq_iff_eq] at gives
    subst gives
    first
      | exact fresh_unknown formed
      | exact fresh_unknown formed.1
      | exact fresh_unknown formed.1.1
      | exact fresh_unknown formed.1.1.1
      | exact fresh_unknown formed.1.1.1.1
      | exact fresh_unknown formed.1.1.1.1.1

/-- No later act gives a name the state knows. -/
theorem not_given (laws : StateLaws σ) {n : String} :
    ∀ {mid : List (Act σ)} {st : State σ}, st.WellFormed = true → st.actsFormed mid = true →
      Known st n → ∀ b ∈ mid, b.gives n = false
  | [], _, _, _, _, b, mem => by cases mem
  | act :: rest, st, wf, formed, known, b, mem => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    rcases List.mem_cons.1 mem with rfl | mem
    · cases gives : b.gives n with
      | false => rfl
      | true => exact absurd known (gives_fresh formed.1 gives)
    · exact not_given laws ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2 formed.2
        ((keepsNames_act laws wf formed.1).known known) b mem

/-- One of the acts makes a value of the name. -/
def ActsMake (acts : List (Act σ)) (n : String) : Prop := ∃ act ∈ acts, mainName act = some n

theorem ActsMake.left {xs ys : List (Act σ)} {n : String} (h : ActsMake xs n) : ActsMake (xs ++ ys) n := by
  obtain ⟨act, mem, main⟩ := h
  exact ⟨act, List.mem_append_left _ mem, main⟩

theorem ActsMake.right {xs ys : List (Act σ)} {n : String} (h : ActsMake ys n) : ActsMake (xs ++ ys) n := by
  obtain ⟨act, mem, main⟩ := h
  exact ⟨act, List.mem_append_right _ mem, main⟩

theorem ActsMake.known (laws : StateLaws σ) {n : String} : ∀ {acts : List (Act σ)} {st : State σ}, st.WellFormed = true →
    st.actsFormed acts = true → ActsMake acts n → Known (st.applyAll acts) n
  | [], _, _, _, h => by
    obtain ⟨_, mem, _⟩ := h
    cases mem
  | act :: rest, st, wf, formed, h => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have wf' := ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2
    obtain ⟨one, mem, main⟩ := h
    rcases List.mem_cons.1 mem with rfl | mem
    · exact (keepsNames_acts laws rest wf' formed.2).known (main_known laws wf main formed.1)
    · exact ActsMake.known laws (acts := rest) (st := st.perform act) wf' formed.2 ⟨one, mem, main⟩

/-! ## What the acts of an atom end in -/

theorem reading_main {q : PlaceAt} {name : String} {act : Act σ} (reading : q.reading name = some act) :
    mainName act = some name := by
  unfold PlaceAt.reading at reading
  split at reading
  · cases reading
    rfl
  · obtain ⟨_, _, is⟩ := Option.map_eq_some_iff.1 reading
    cases is
    rfl

/-- The last act that forms a run names it. -/
theorem RunForm.last {rd : ActReads σ} {name : String} {run : RunBorrow} {made : RunSource} {lo hi : String}
    {ty : σ.Ty} {form : List (Act σ)} (h : RunForm rd name run made lo hi ty form) :
    ∃ init last, form = init ++ [last] ∧ mainName last = some name := by
  cases h with
  | known => exact ⟨[], _, rfl, rfl⟩
  | part => exact ⟨[], _, rfl, rfl⟩
  | below => exact ⟨[_], _, rfl, rfl⟩

theorem run_last {rd : ActReads σ} {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree} {acts : List (Act σ)}
    {made : RunSource} (found : runActs rd name fuel run e = some (acts, made)) :
    ∃ init last, acts = init ++ [last] ∧ mainName last = some name := by
  cases fuel with
  | zero =>
    unfold runActs at found
    cases found
  | succ fuel =>
    obtain ⟨bs, _, ls, _, us, _, _, form, parts, rfl⟩ := run_cases found
    obtain ⟨init, last, rfl, main⟩ := parts.forms.last
    exact ⟨bs ++ ls ++ us ++ init, last, by simp only [List.append_assoc], main⟩

theorem measure_last {rd : ActReads σ} {name : String} {fuel : Nat} {p b : Tree} {how : MeasureRead}
    {acts : List (Act σ)} (found : measureActs rd name fuel p b how = some acts) :
    ∃ init last, acts = init ++ [last] ∧ mainName last = some name := by
  cases fuel with
  | zero =>
    unfold measureActs at found
    cases found
  | succ fuel =>
    cases how with
    | elements | entries =>
      unfold measureActs at found
      split at found
      · obtain ⟨⟨as, _⟩, _, is⟩ := Option.map_eq_some_iff.1 found
        cases is
        exact ⟨as, _, rfl, rfl⟩
      · split at found
        · obtain ⟨⟨as, _⟩, _, is⟩ := Option.map_eq_some_iff.1 found
          cases is
          exact ⟨as, _, rfl, rfl⟩
        · obtain ⟨⟨as, q⟩, _, found⟩ := Option.bind_eq_some_iff.1 found
          obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
          obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
          cases found
          exact ⟨as, _, rfl, rfl⟩
    | _ =>
      unfold measureActs at found
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨⟨as, q⟩, _, found⟩ := Option.bind_eq_some_iff.1 found
      dsimp only at found
      split at found
      · cases found
        exact ⟨as, _, rfl, rfl⟩
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        cases found
        exact ⟨as, _, rfl, rfl⟩

/-- An atom's acts end in the one that names its value, but that a `move` then takes the
binding. -/
theorem atom_last {rd : ActReads σ} {name x : String} {fuel : Nat} {a : Tree} {acts : List (Act σ)}
    (gives : atomActs rd name fuel a = some (acts, x)) :
    ∃ init last rest, acts = init ++ [last] ++ rest ∧ mainName last = some x ∧
      (rest = [] ∨ ∃ root ver, rest = [.write root [] .consumed ver]) := by
  cases fuel with
  | zero =>
    unfold atomActs at gives
    cases gives
  | succ fuel =>
    unfold atomActs at gives
    split at gives
    · split at gives
      · obtain ⟨_, _, is⟩ := Option.map_eq_some_iff.1 gives
        cases is
        exact ⟨[], _, [], rfl, rfl, .inl rfl⟩
      · cases gives
    · split at gives
      · obtain ⟨⟨as, made⟩, found, is⟩ := Option.map_eq_some_iff.1 gives
        cases is
        obtain ⟨init, last, whole, main⟩ := run_last found
        exact ⟨init, last, [], by rw [List.append_nil]; exact whole, main, .inl rfl⟩
      · split at gives
        · obtain ⟨⟨as, p⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
          obtain ⟨⟨bs, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
          obtain ⟨all, made, gives⟩ := Option.bind_eq_some_iff.1 gives
          obtain ⟨same, named⟩ := Prod.mk.inj (Option.some.inj gives)
          subst x
          subst acts
          unfold selectingActs at made
          obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨map, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨keys, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.1 made
          cases made
          refine ⟨as ++ [map] ++ (bs ++ [keys]) ++
            [.measureThrough (name ++ " count") (name ++ " set") [] "len"],
            .entries name (name ++ " length") (name ++ " map") (name ++ " set") ty (.name (name ++ " count")),
            [], ?_, rfl, .inl rfl⟩
          rw [List.append_nil, List.append_assoc (as ++ [map] ++ (bs ++ [keys]))]
          rfl
        · obtain ⟨⟨as, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
          obtain ⟨_, _, gives⟩ := Option.bind_eq_some_iff.1 gives
          dsimp only at gives
          split at gives
          · obtain ⟨⟨_,_⟩,_,gives⟩ := Option.bind_eq_some_iff.1 gives
            obtain ⟨⟨_,_⟩,_,gives⟩ := Option.bind_eq_some_iff.1 gives
            cases gives
            have pair (a b : Act σ) : as ++ [a,b] = as ++ [a] ++ [b] := by simp
            unfold descriptorActs
            rw [pair]
            exact ⟨_,_,[],by rw [List.append_nil],rfl,.inl rfl⟩
          ·
            obtain ⟨form, one, gives⟩ := Option.bind_eq_some_iff.1 gives
            cases gives
            refine ⟨as, form, [], by rw [List.append_nil], ?_, .inl rfl⟩
            unfold PlaceAt.forming at one
            split at one
            · cases one
              rfl
            · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 one
              rfl
    · cases gives
    · obtain ⟨⟨as, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
      dsimp only at gives
      split at gives
      · next _ r _ _ =>
        split at gives
        · cases gives
          exact ⟨as, .read name r [], [.write r [] .consumed (name ++ " consumed")],
            by simp only [List.append_assoc, List.cons_append, List.nil_append], rfl, .inr ⟨_, _, rfl⟩⟩
        · cases gives
      · cases gives
    · split at gives
      · obtain ⟨as, found, is⟩ := Option.map_eq_some_iff.1 gives
        cases is
        obtain ⟨init, last, whole, main⟩ := measure_last found
        exact ⟨init, last, [], by rw [List.append_nil]; exact whole, main, .inl rfl⟩
      · obtain ⟨⟨as, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
        obtain ⟨act, reading, gives⟩ := Option.bind_eq_some_iff.1 gives
        cases gives
        exact ⟨as, act, [], by rw [List.append_nil], reading_main reading, .inl rfl⟩
    · cases gives

theorem atom_makes {rd : ActReads σ} {name x : String} {fuel : Nat} {a : Tree} {acts : List (Act σ)}
    (gives : atomActs rd name fuel a = some (acts, x)) : ActsMake acts x := by
  obtain ⟨init, last, rest, rfl, main, _⟩ := atom_last gives
  exact ⟨last, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), main⟩

/-! ## What a run's source is -/

/-- The four ways a run is formed of its base's place (`runSource`). -/
theorem source_cases {rd : ActReads σ} {run : RunBorrow} {q : PlaceAt} {ty : σ.Ty} {made : RunSource}
    (found : runSource rd run q ty = some made) :
    ∃ baseTy tc mode, rd.exprTy (.node "expr" [.node "atom" [run.base]]) = some baseTy ∧ σ.rangeCells = some tc ∧
      tc.rangeKind baseTy = some mode ∧ made.mode = mode ∧
      (((σ.referent ty).any (σ.sameTy baseTy) = true ∧ q.path = [] ∧ made.below = [] ∧
          (∃ parent, q.through = some parent ∧ made.parent = some parent) ∧
          ∀ root path, made.place = some (root, path) → ∃ rp, q.referent = some rp ∧
            rp.path.contains (.index "*") = false ∧ root = rp.root ∧ path = rp.path) ∨
        ((σ.referent ty).any (σ.sameTy baseTy) = false ∧
          ((∃ root, q.root = some root ∧ made.place = some (root, q.path) ∧ made.parent = none) ∨
            (q.root = none ∧ made.parent = none ∧ ∃ rp, q.referent = some rp ∧
              rp.path.contains (.index "*") = false ∧ rp.run = false ∧ made.place = some (rp.root, rp.path ++ q.path)) ∨
            (q.root = none ∧ made.place = none ∧ made.below = q.path ∧
              ∃ parent, q.through = some parent ∧ made.parent = some parent)))) := by
  unfold runSource at found
  obtain ⟨baseTy, typed, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨tc, cells, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨mode, kind, found⟩ := Option.bind_eq_some_iff.1 found
  dsimp only at found
  split at found
  · next same =>
    obtain ⟨_, empty, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨parent, through, found⟩ := Option.bind_eq_some_iff.1 found
    cases found
    have empty : q.path = [] := by
      unfold guard at empty
      split at empty
      · next is => exact List.isEmpty_iff.1 is
      · cases empty
    refine ⟨baseTy, tc, mode, typed, cells, kind, rfl, .inl ⟨same, empty, rfl, ⟨parent, through, rfl⟩, ?_⟩⟩
    intro root path place
    obtain ⟨rp, known, is⟩ := Option.map_eq_some_iff.1 place
    cases is
    obtain ⟨referent, plain⟩ := Option.filter_eq_some_iff.1 known
    exact ⟨rp, referent, by simpa using plain, rfl, rfl⟩
  · next other =>
    have other : (σ.referent ty).any (σ.sameTy baseTy) = false := by simpa using other
    split at found
    · next root known =>
      cases found
      exact ⟨baseTy, tc, mode, typed, cells, kind, rfl, .inr ⟨other, .inl ⟨root, known, rfl, rfl⟩⟩⟩
    · next none_ =>
      split at found
      · next rp known =>
        cases found
        obtain ⟨known, whole⟩ := Option.filter_eq_some_iff.1 known
        obtain ⟨referent, plain⟩ := Option.filter_eq_some_iff.1 known
        exact ⟨baseTy, tc, mode, typed, cells, kind, rfl, .inr ⟨other, .inr (.inl ⟨none_, rfl, rp, referent,
          by simpa using plain, by simpa using whole, rfl⟩)⟩⟩
      · obtain ⟨parent, through, found⟩ := Option.bind_eq_some_iff.1 found
        cases found
        exact ⟨baseTy, tc, mode, typed, cells, kind, rfl, .inr ⟨other, .inr (.inr ⟨none_, rfl, rfl, parent, through, rfl⟩)⟩⟩

/-! ## The names of a place are those its acts give -/

/-- The first step's offset, where it has one, is a name one of the acts gives. -/
def FirstMade (acts : List (Act σ)) (path : SPath) : Prop := ∀ n ∈ SPath.subscripts (path.take 1), ActsMake acts n

theorem FirstMade.nil (acts : List (Act σ)) : FirstMade acts [] := fun _ mem => by cases mem

theorem FirstMade.join {acts : List (Act σ)} {xs ys : SPath} (one : FirstMade acts xs) (two : FirstMade acts ys) :
    FirstMade acts (xs ++ ys) := by
  cases xs with
  | nil => exact two
  | cons x xs => exact one

theorem FirstMade.left {xs ys : List (Act σ)} {path : SPath} (h : FirstMade xs path) : FirstMade (xs ++ ys) path :=
  fun n mem => (h n mem).left

theorem FirstMade.right {xs ys : List (Act σ)} {path : SPath} (h : FirstMade ys path) : FirstMade (xs ++ ys) path :=
  fun n mem => (h n mem).right

theorem steps_first {rd : ActReads σ} {name : String} {fuel j : Nat} {steps : List Tree} {acts : List (Act σ)}
    {path : SPath} (gives : stepsActs rd name fuel j steps = some (acts, path)) : FirstMade acts path := by
  cases fuel with
  | zero =>
    unfold stepsActs at gives
    cases gives
  | succ fuel =>
    cases steps with
    | nil =>
      unfold stepsActs at gives
      cases gives
      exact .nil _
    | cons s rest =>
      rcases steps_cons gives with ⟨_, _, _, as, i, bs, tail, _, _, _, _, one, _, rfl, rfl⟩ | ⟨step, tail, _, no, _, rfl⟩
      · intro n mem
        have mem : n ∈ [i] := mem
        rw [List.mem_singleton.1 mem]
        exact (atom_makes one).left
      · intro n mem
        cases step with
        | index i => exact absurd rfl (no i)
        | field => cases mem
        | payload => cases mem

/-- Each offset of a path is a name one of its acts makes a value of. -/
theorem steps_made {rd : ActReads σ} {name : String} : ∀ {steps : List Tree} {fuel j : Nat} {acts : List (Act σ)}
    {path : SPath}, stepsActs rd name fuel j steps = some (acts, path) → ∀ n ∈ SPath.subscripts path, ActsMake acts n
  | steps, 0, _, _, _, gives => by
    unfold stepsActs at gives
    cases gives
  | [], fuel + 1, _, _, _, gives => by
    unfold stepsActs at gives
    cases gives
    intro n mem
    cases mem
  | s :: rest, fuel + 1, _, _, _, gives => by
    rcases steps_cons gives with ⟨_, _, _, as, i, bs, tail, _, _, _, _, one, more, rfl, rfl⟩ | ⟨step, tail, _, no, more, rfl⟩
    · intro n mem
      have mem : n ∈ i :: SPath.subscripts tail := mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact (atom_makes one).left
      · exact (steps_made more n mem).right
    · intro n mem
      cases step with
      | index i => exact absurd rfl (no i)
      | field => exact steps_made more n mem
      | payload => exact steps_made more n mem

/-- The acts of a place make a value of each offset of its path and of the reference it goes
through. -/
theorem place_made {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree} {acts : List (Act σ)} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (acts, at_)) :
    (∀ n ∈ SPath.subscripts at_.path, ActsMake acts n) ∧ ∀ ref, at_.through = some ref → ActsMake acts ref := by
  cases fuel with
  | zero =>
    unfold placeActs at found
    cases found
  | succ fuel =>
    obtain ⟨x, r, steps, _, _, ⟨_, gives, _, none_, _⟩ | ⟨_, _, _, as, _, _, gives, is, _, goes, _⟩ |
      ⟨_, _, _, run, as, made, bs, _, _, _, _, ran, gives, is, _, goes, _⟩⟩ := place_cases found
    · refine ⟨steps_made gives, fun ref through => ?_⟩
      rw [none_] at through
      cases through
    · subst is
      refine ⟨fun n mem => (steps_made gives n mem).right (xs := [_]), fun ref through => ?_⟩
      rw [goes] at through
      cases through
      exact ⟨_, List.mem_cons_self, rfl⟩
    · subst is
      refine ⟨fun n mem => (steps_made gives n mem).right, fun ref through => ?_⟩
      rw [goes] at through
      cases through
      obtain ⟨init, last, rfl, main⟩ := run_last ran
      exact ActsMake.left ⟨last, List.mem_append_right _ List.mem_cons_self, main⟩

/-- Steps whose path is empty are none. -/
theorem steps_none {rd : ActReads σ} {name : String} {steps : List Tree} {fuel j : Nat} {as : List (Act σ)}
    (gives : stepsActs rd name fuel j steps = some (as, [])) : steps = [] ∧ as = [] := by
  cases fuel with
  | zero =>
    unfold stepsActs at gives
    cases gives
  | succ fuel =>
    cases steps with
    | nil =>
      unfold stepsActs at gives
      cases gives
      exact ⟨rfl, rfl⟩
    | cons s rest =>
      rcases steps_cons gives with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, is⟩ | ⟨_, _, _, _, _, is⟩
      · cases is
      · cases is

/-- Where no step follows the reference a place goes through, the last act of the place
gives that reference. -/
theorem place_last {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree} {acts : List (Act σ)} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (acts, at_)) (empty : at_.path = []) {ref : String}
    (through : at_.through = some ref) : ∃ init last, acts = init ++ [last] ∧ mainName last = some ref := by
  cases fuel with
  | zero =>
    unfold placeActs at found
    cases found
  | succ fuel =>
    obtain ⟨x, r, steps, _, _, ⟨_, _, _, none_, _⟩ | ⟨_, _, _, as, _, _, gives, is, _, goes, _⟩ |
      ⟨_, _, _, run, as, made, bs, _, _, _, _, ran, gives, is, _, goes, _⟩⟩ := place_cases found
    · rw [none_] at through
      cases through
    · rw [empty] at gives
      obtain ⟨_, rfl⟩ := steps_none gives
      rw [goes] at through
      cases through
      exact ⟨[], _, is, rfl⟩
    · rw [empty] at gives
      obtain ⟨_, rfl⟩ := steps_none gives
      rw [goes] at through
      cases through
      obtain ⟨init, last, rfl, main⟩ := run_last ran
      exact ⟨init, last, by rw [is, List.append_nil], main⟩

/-- The paths a reading gives the places its bindings refer to have no offset it knows. -/
def WildPlaces (rd : ActReads σ) : Prop :=
  ∀ r rp, rd.place r = some rp → ∀ n ∈ SPath.subscripts rp.path, n = "*"

theorem wild_first {rd : ActReads σ} (wild : WildPlaces rd) {r : String} {rp : ReferentPlace}
    (known : rd.place r = some rp) (plain : rp.path.contains (.index "*") = false) (acts : List (Act σ)) :
    FirstMade acts rp.path := by
  intro n mem
  unfold SPath.subscripts at mem
  obtain ⟨step, listed, is⟩ := List.mem_filterMap.1 mem
  have listed := List.mem_of_mem_take listed
  have star := wild r rp known n (by
    unfold SPath.subscripts
    exact List.mem_filterMap.2 ⟨step, listed, is⟩)
  subst star
  have step_ : step = .index "*" := by
    cases step with
    | index i =>
      have is : some i = some "*" := is
      rw [Option.some.inj is]
    | field => cases is
    | payload => cases is
  rw [step_] at listed
  have there : rp.path.contains (.index "*") = true := List.contains_iff_mem.2 listed
  rw [there] at plain
  cases plain

/-- The names the acts of a place give it. -/
structure PlaceMade (acts : List (Act σ)) (q : PlaceAt) : Prop where
  through : ∀ ref, q.through = some ref → ActsMake acts ref
  path : FirstMade acts q.path
  referent : ∀ rp, q.referent = some rp → rp.path.contains (.index "*") = false → FirstMade acts rp.path

/-- The place the acts of a run form it at is read by names they give. -/
def SourceMade (acts : List (Act σ)) (made : RunSource) : Prop :=
  ∀ root path, made.place = some (root, path) → FirstMade acts path

theorem source_made {rd : ActReads σ} {run : RunBorrow} {q : PlaceAt} {ty : σ.Ty} {made : RunSource}
    {acts : List (Act σ)} (found : runSource rd run q ty = some made) (names : PlaceMade acts q) :
    SourceMade acts made := by
  intro root path place
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, known⟩ | ⟨_, ⟨_, _, is, _⟩ | ⟨_, _, rp, referent, plain, _, is⟩ |
    ⟨_, none_, _⟩⟩⟩ := source_cases found
  · obtain ⟨rp, referent, plain, _, rfl⟩ := known root path place
    exact names.referent rp referent plain
  · rw [is] at place
    cases place
    exact names.path
  · rw [is] at place
    cases place
    exact (names.referent rp referent plain).join names.path
  · rw [none_] at place
    cases place

theorem names_made {rd : ActReads σ} (wild : WildPlaces rd) : ∀ fuel,
    (∀ name p acts q, placeActs rd name fuel p = some (acts, q) → PlaceMade acts q) ∧
      ∀ name run e acts made, runActs rd name fuel run e = some (acts, made) → SourceMade acts made
  | 0 => by
    refine ⟨fun name p acts q found => ?_, fun name run e acts made found => ?_⟩
    · unfold placeActs at found
      cases found
    · unfold runActs at found
      cases found
  | fuel + 1 => by
    obtain ⟨places, runs⟩ := names_made wild fuel
    refine ⟨fun name p acts q found => ?_, fun name run e acts made found => ?_⟩
    · obtain ⟨x, r, steps, _, _, cases_⟩ := place_cases found
      rcases cases_ with ⟨_, gives, _, direct, none_⟩ | ⟨_, _, _, as, _, _, gives, rfl, _, through, referent⟩ |
        ⟨_, _, _, run, as, made, bs, _, _, _, _, formed, gives, rfl, _, through, referent⟩
      · refine ⟨fun ref is => ?_, steps_first gives, fun rp is => ?_⟩
        · rw [direct] at is
          cases is
        · rw [none_] at is
          cases is
      · refine ⟨fun ref is => ?_, ?_, fun rp is plain => ?_⟩
        · rw [through] at is
          cases is
          exact ⟨_, List.mem_cons_self, rfl⟩
        · exact (steps_first gives).right (xs := [_])
        · rw [referent] at is
          exact wild_first wild is plain _
      · refine ⟨fun ref is => ?_, (steps_first gives).right, fun rp is _ => ?_⟩
        · rw [through] at is
          cases is
          obtain ⟨init, last, rfl, main⟩ := run_last formed
          exact ActsMake.left ⟨last, List.mem_append_right _ List.mem_cons_self, main⟩
        · rw [referent] at is
          obtain ⟨⟨root, path⟩, place, is⟩ := Option.map_eq_some_iff.1 is
          cases is
          exact (runs _ _ _ _ _ formed root path place).left
    · obtain ⟨bs, q, ls, _, us, _, _, form, parts, rfl⟩ := run_cases found
      have made_ := source_made parts.source (places _ _ _ _ parts.base)
      exact fun root path place => ((made_ root path place).left.left).left

/-- The endpoints' acts give none of the names that the place the forming act uses is read
by. -/
theorem form_apart (laws : StateLaws σ) {rd : ActReads σ} (wild : WildPlaces rd) {st : State σ}
    (wf : st.WellFormed = true) {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree}
    {bs ls us form later : List (Act σ)} {q : PlaceAt} {lo hi : String} {ty : σ.Ty} {made : RunSource}
    (parts : RunActsOf rd name fuel run e bs q ls lo us hi ty made form)
    (formed : st.actsFormed (bs ++ ((ls ++ us) ++ later)) = true) :
    ∀ p ∈ formTarget form, ∀ b ∈ ls ++ us, ∀ n ∈ p.namesTo 1, b.gives n = false := by
  intro p hp b hb n hn
  rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨first, mid, _⟩ := formed
  have names := (names_made wild fuel).1 _ _ _ _ parts.base
  have makes : ActsMake bs n := by
    have forms := parts.forms
    cases forms with
    | known root path place =>
      have hp : p ∈ [(⟨.root root, path⟩ : ActPath)] := hp
      rw [List.mem_singleton.1 hp] at hn
      exact source_made parts.source names root path place n hn
    | part => cases hp
    | below parent baseTy place parent_ below_ _ =>
      have hp : p ∈ [(⟨.through parent, made.below⟩ : ActPath)] := hp
      rw [List.mem_singleton.1 hp] at hn
      obtain ⟨_, _, _, _, _, _, _, ⟨_, _, empty, _⟩ | ⟨_, ⟨_, _, is, _⟩ | ⟨_, _, _, _, _, _, is⟩ |
        ⟨_, _, below, parent', through, is⟩⟩⟩ := source_cases parts.source
      · exact absurd empty below_
      · rw [place] at is
        cases is
      · rw [place] at is
        cases is
      · rw [parent_] at is
        cases is
        rcases List.mem_cons.1 hn with rfl | hn
        · exact names.through _ through
        · rw [below] at hn
          exact names.path n hn
  exact not_given laws (acts_wellFormed laws wf first) mid (makes.known laws wf first) b hb

end DescribeProof
end Kernel
