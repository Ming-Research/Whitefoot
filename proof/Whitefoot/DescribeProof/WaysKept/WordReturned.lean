module

public import Whitefoot.DescribeProof.WaysKept.ContainerTypes
public import Whitefoot.OwnProofs.Consequences

/-!
# The descriptor words of two values of one type (#2136)

A caller's reference may name a descriptor word below what a call may write whole.
The call then leaves a new value there, of the same type, and the word is found in
it by its path alone. No step of the type leads to that path, so it ends at a word
of a storage, a number of a map's table or a boundary of a run of segments. In
every value of the type that holds a word [WIN-1, OP-13]. A key set's keys are the
one other place with 64-bit integers, and a word a reference may name is none of
those (`unled_word`).
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof.ReferencesSelect (tagsIn_below typeStep_ne_nil)

variable {σ : StateSetting} {Ty : Type} {tc : TypeCells Ty} {placeTy : σ.Ty → Option Ty}

private theorem part_at {heap : Bool} {tag i : Nat} {ps : Parts} {rest : Path} {c : Owned}
    (h : (Owned.agg heap tag ps).at? (i :: rest) = some c) :
    ∃ w, ps.get? i = some (some w) ∧ w.at? rest = some c := by
  simp only [Owned.at?] at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h

private theorem int_whole {b : Nat} {s : Bool} {z : Int} {rest : Path} {c : Owned}
    (h : (Owned.int b s z).at? rest = some c) : rest = [] ∧ c = .int b s z := by
  cases rest with
  | nil => exact ⟨rfl, by simpa [Owned.at?] using h.symm⟩
  | cons => simp [Owned.at?] at h

private theorem unit_int {rest : Path} {b : Nat} {s : Bool} {z : Int} :
    Owned.unit.at? rest ≠ some (.int b s z) := by
  cases rest <;> simp [Owned.at?]

/-- A value of a descriptor word's type is a 64-bit integer. -/
theorem word_int (law : LawfulCells tc) {n : Nat} {w : Owned} (h : fitsF tc n tc.word w [] = true) :
    w.isInt 64 false = true := by
  have prim := law.word_primitive
  have plain := law.primitive_not_handle _ prim
  cases n with
  | zero => simp [fitsF] at h
  | succ n =>
  cases w with
  | int | float | unit => exact (law.word_scalar _).symm.trans (by simpa [fitsF, prim] using h)
  | agg | keyed | handle => simp [fitsF, prim, plain] at h

private theorem only_int : ∀ (i : Nat) (ps : Parts) (w : Owned), ps.wordsOnly = true → ps.get? i = some (some w) →
    ∃ b s z, w = .int b s z := by
  intro i
  induction i with
  | zero =>
    intro ps w only got
    cases ps with
    | nil | vacant => simp [Parts.get?] at got
    | full x rest =>
      obtain rfl : x = w := by simpa [Parts.get?] using got
      cases x with
      | int => exact ⟨_, _, _, rfl⟩
      | _ => simp [Parts.wordsOnly] at only
  | succ i ih =>
    intro ps w only got
    cases ps with
    | nil => simp [Parts.get?] at got
    | vacant => simp [Parts.wordsOnly] at only
    | full x rest =>
      cases x with
      | int => exact ih rest w (by simpa [Parts.wordsOnly] using only) (by simpa [Parts.get?] using got)
      | _ => simp [Parts.wordsOnly] at only

private theorem bounds_words {total : Int} : ∀ (n : Nat) (ps : Parts) (low : Int) (j : Nat) (w : Owned),
    boundsUp tc total low n ps = true → ps.get? j = some (some w) → tc.scalar tc.word w = true := by
  intro n
  induction n with
  | zero =>
    intro ps low j w up got
    cases ps with
    | nil => simp [Parts.get?] at got
    | vacant => simp [boundsUp] at up
    | full x rest =>
      cases x with
      | int b s z =>
        cases rest with
        | nil =>
          simp only [boundsUp, Bool.and_eq_true] at up
          cases j with
          | zero =>
            obtain rfl : Owned.int b s z = w := by simpa [Parts.get?] using got
            exact up.1.1
          | succ => simp [Parts.get?] at got
        | _ => simp [boundsUp] at up
      | _ => simp [boundsUp] at up
  | succ n ih =>
    intro ps low j w up got
    cases ps with
    | nil => simp [Parts.get?] at got
    | vacant => simp [boundsUp] at up
    | full x rest =>
      cases x with
      | int b s z =>
        simp only [boundsUp, Bool.and_eq_true] at up
        cases j with
        | zero =>
          obtain rfl : Owned.int b s z = w := by simpa [Parts.get?] using got
          exact up.1.1
        | succ j => exact ih rest z j w up.2 (by simpa [Parts.get?] using got)
      | _ => simp [boundsUp] at up

/-- Past the slots a storage that is no map has the boundaries of its segments alone. -/
private theorem window_rest (law : LawfulCells tc) {T e : Ty} {m : Nat} {b d : Owned} {i k : Nat} {r : Path}
    (shape : fitsF tc m T b [] = true) (el : tc.elem T = some e) (plain : tc.keyed T = false) (ne : i ≠ Layout.slots)
    (found : b.at? (i :: k :: r) = some d) : d.isInt 64 false = true := by
  cases m with
  | zero => simp [fitsF] at shape
  | succ m =>
  cases b with
  | keyed => simp [fitsF] at shape
  | int | float | unit | handle => simp [Owned.at?] at found
  | agg heap tag ps =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, el, plain, nodeFits, Option.isNone_some, Bool.false_or] at shape
    obtain ⟨⟨_, _, _, header⟩, shaped, _⟩ := shape
    obtain ⟨_, _, _, _, len, _, _, cap, _, _, head, _, _, _, rest, eq⟩ := window_form shaped
    cases eq
    obtain ⟨w, part, inside⟩ := part_at found
    rcases i with _ | _ | _ | _ | i
    · cases part
      exact absurd (int_whole inside).1 (List.cons_ne_nil _ _)
    · cases part
      exact absurd (int_whole inside).1 (List.cons_ne_nil _ _)
    · cases part
      exact absurd (int_whole inside).1 (List.cons_ne_nil _ _)
    · exact absurd rfl ne
    · have got : rest.get? i = some (some w) := by simpa [Parts.get?] using part
      have after : afterSlots tc T len cap rest = true := (window_iff.mp shaped).1.2.2
      cases rest with
      | nil => simp [Parts.get?] at got
      | vacant => simp [afterSlots] at after
      | full y tail =>
        cases y with
        | agg _ _ bounds =>
          cases tail with
          | nil =>
            cases i with
            | succ => simp [Parts.get?] at got
            | zero =>
              cases got
              obtain ⟨v, inner, last⟩ := part_at inside
              simp only [headerFits, Bool.and_eq_true] at header
              have bounded : boundsFit tc len cap bounds = true := header.2.2
              have scalar : tc.scalar tc.word v = true := by
                cases bounds with
                | nil | vacant => simp [boundsFit] at bounded
                | full y tail =>
                  cases y with
                  | int =>
                    simp only [boundsFit, Bool.and_eq_true] at bounded
                    exact bounds_words _ _ _ k v bounded.2 inner
                  | _ => simp [boundsFit] at bounded
              have good : v.isInt 64 false = true := (law.word_scalar v).symm.trans scalar
              obtain ⟨_, rfl, _⟩ := Owned.isInt_iff.mp good
              obtain ⟨_, rfl⟩ := int_whole last
              exact good
          | _ => simp [afterSlots] at after
        | _ => simp [afterSlots] at after

private theorem map_form {T e : Ty} {m : Nat} {b : Owned} (shape : fitsF tc m T b [] = true)
    (plain : (tc.primitive T || tc.handle T) = false) (el : tc.elem T = some e) (keyed : tc.keyed T = true) :
    ∃ h t cap s, b = .agg h t (.full .unit (.full (.int 64 false cap) (.full .unit (.full (.keyed s)
      (.full (.keyed (.nil (.map true))) .nil))))) ∧ tc.scalar tc.word (.int 64 false cap) = true := by
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.mp plain
  cases m with
  | zero => simp [fitsF] at shape
  | succ m =>
  cases b with
  | keyed | int | float | unit | handle => simp [fitsF, np, nh] at shape
  | agg heap tag ps =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, el, keyed] at shape
    obtain ⟨_, body⟩ := shape
    split at body
    · simp only [Bool.and_eq_true] at body
      exact ⟨_, _, _, _, rfl, body.1.1.1.2⟩
    · cases body

private theorem keySet_low (law : LawfulCells tc) {T : Ty} {m i : Nat} {b d : Owned} (shape : fitsF tc m T b [] = true)
    (el : tc.elem T = none) (variants : tc.variants T = []) (keys : (tc.keySet T && (tc.fields T).isEmpty) = true)
    (low : i < Layout.slots) (found : b.at? [i] = some d) : d.isInt 64 false = true := by
  cases m with
  | zero => simp [fitsF] at shape
  | succ m =>
  cases b with
  | keyed => simp [fitsF] at shape
  | int | float | unit | handle => simp [Owned.at?] at found
  | agg heap tag ps =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, el, variants, keys] at shape
    obtain ⟨_, _, set, words⟩ := shape
    obtain ⟨_, _, _, _, eq⟩ := RowHeldFit.keySet_form set
    cases eq
    simp only [wordsFit, Bool.and_eq_true] at words
    obtain ⟨w, part, inside⟩ := part_at found
    have three : i = 0 ∨ i = 1 ∨ i = 2 := by
      have : i < 3 := low
      omega
    rcases three with rfl | rfl | rfl <;> cases part <;> obtain ⟨_, rfl⟩ := int_whole inside
    · exact (law.word_scalar _).symm.trans words.1.1
    · exact (law.word_scalar _).symm.trans words.1.2
    · exact (law.word_scalar _).symm.trans words.2

/-- A path to a 64-bit integer in a value begins with a step of the value's type, or
is of one part past a storage's words, or leads to such an integer in every value of
the type that has the path. -/
theorem step_or_word (cover : StepsCover σ tc placeTy) (law : LawfulCells tc) {t : σ.Ty} {T : Ty}
    (known : placeTy t = some T) {n : Nat} {a : Owned} (fit : fitsF tc n T a [] = true) {i : Nat} {rest : Path}
    {c : Owned} (found : a.at? (i :: rest) = some c) (int : c.isInt 64 false = true) :
    (∃ p q u, i :: rest = p ++ q ∧ TypeStep σ a.tag? t p u) ∨ (rest = [] ∧ Layout.slots ≤ i) ∨
      ∀ m b d, fitsF tc m T b [] = true → b.at? (i :: rest) = some d → d.isInt 64 false = true := by
  obtain ⟨_, rfl, _⟩ := Owned.isInt_iff.mp int
  by_cases beyond : rest = [] ∧ Layout.slots ≤ i
  · exact .inr (.inl beyond)
  have low : rest = [] → i < Layout.slots := fun none_ => Nat.lt_of_not_le fun le => beyond ⟨none_, le⟩
  have whole := fit
  cases n with
  | zero => simp [fitsF] at fit
  | succ n =>
  cases a with
  | keyed => simp [fitsF] at fit
  | int | float | unit | handle => simp [Owned.at?] at found
  | agg heap tag ps =>
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, Bool.not_eq_true'] at fit
  obtain ⟨⟨⟨np, nh⟩, _⟩, body⟩ := fit
  have plain : (tc.primitive T || tc.handle T) = false := by rw [np, nh]; rfl
  obtain ⟨w, part, inside⟩ := part_at found
  cases el : tc.elem T with
  | none =>
    simp only [el] at body
    by_cases keys : tc.variants T = [] ∧ (tc.keySet T && (tc.fields T).isEmpty) = true
    · obtain ⟨variants, keys⟩ := keys
      simp only [variants] at body
      rw [ite_eq_left (Bool.and_eq_true_iff.mp keys), Bool.and_eq_true] at body
      obtain ⟨_, _, _, rfl⟩ := only_int i ps w body.1 part
      obtain ⟨rfl, _⟩ := int_whole inside
      exact .inr (.inr fun m b d shape at_ => keySet_low law shape el variants keys (low rfl) at_)
    · have typed : ∃ v, partTy tc T (.agg heap tag ps) i = some v := by
        unfold partTy
        cases variants : tc.variants T with
        | nil =>
          have no : ¬ (tc.keySet T = true ∧ (tc.fields T).isEmpty = true) :=
            fun yes => keys ⟨variants, Bool.and_eq_true_iff.mpr yes⟩
          simp only [variants] at body
          rw [ite_eq_right no] at body
          exact partsFitF_ty 0 _ ps i w body part
        | cons vs more =>
          simp only [variants, Bool.and_eq_true] at body
          obtain ⟨_, fields⟩ := body
          split at fields
          · rename_i fs chosen
            obtain ⟨ft, hf⟩ := partsFitF_ty 0 _ ps i w fields part
            refine ⟨ft, ?_⟩
            show (((vs :: more)[tag]?).getD [])[i]? = some ft
            rw [chosen]
            exact hf
          · cases fields
      obtain ⟨v, typed⟩ := typed
      obtain ⟨u, _, step⟩ := cover.parts t T v (.agg heap tag ps) i known plain el typed
      exact .inl ⟨[i], rest, u, rfl, step⟩
  | some e =>
    cases rest with
    | nil =>
      have low := low rfl
      cases keyed : tc.keyed T with
      | false =>
        have path : wordPath tc T [i] = true := by simp [wordPath, np, nh, el, keyed, low]
        refine .inr (.inr fun m b d shape at_ => ?_)
        obtain ⟨w', here, fits⟩ := RowHeldFit.word_at law path shape rfl
        obtain rfl := Option.some.inj (here.symm.trans at_)
        exact word_int law (fits [])
      | true =>
        obtain ⟨_, _, _, _, eq, _⟩ := map_form whole plain el keyed
        cases eq
        have three : i = 0 ∨ i = 1 ∨ i = 2 := by
          have : i < 3 := low
          omega
        rcases three with rfl | rfl | rfl
        · cases part
          exact absurd inside unit_int
        · refine .inr (.inr fun m b d shape at_ => ?_)
          obtain ⟨_, _, _, _, rfl, scalar⟩ := map_form shape plain el keyed
          obtain ⟨_, part, inside⟩ := part_at at_
          cases part
          obtain ⟨_, rfl⟩ := int_whole inside
          exact (law.word_scalar _).symm.trans scalar
        · cases part
          exact absurd inside unit_int
    | cons k r =>
      by_cases slot : i = Layout.slots
      · subst slot
        obtain ⟨u, _, step⟩ := cover.slots t T e (Owned.agg heap tag ps).tag? k known plain el
        exact .inl ⟨[Layout.slots, k], r, u, rfl, step⟩
      cases keyed : tc.keyed T with
      | false => exact .inr (.inr fun m b d shape at_ => window_rest law shape el keyed slot at_)
      | true =>
        obtain ⟨_, _, _, _, eq, _⟩ := map_form whole plain el keyed
        cases eq
        have entry : ∀ {v : Owned}, (Owned.keyed (.nil (.map true))).at? (k :: r) = some v →
            r = [] ∧ v = .int 64 false k := by
          intro v h
          exact int_whole (by
            simpa [Owned.at?, Sparse.get, Sparse.numbers, Sparse.find?, Sparse.unpack, Sparse.absent] using h)
        rcases i with _ | _ | _ | _ | _ | i
        · cases part
          exact absurd inside unit_int
        · cases part
          exact absurd (int_whole inside).1 (List.cons_ne_nil _ _)
        · cases part
          exact absurd inside unit_int
        · exact absurd rfl slot
        · cases part
          obtain ⟨_, same⟩ := entry inside
          refine .inr (.inr fun m b d shape at_ => ?_)
          obtain ⟨_, _, _, _, rfl, _⟩ := map_form shape plain el keyed
          obtain ⟨_, part, inside⟩ := part_at at_
          cases part
          obtain ⟨_, rfl⟩ := entry inside
          rw [← same]
          exact int
        · simp [Parts.get?] at part

/-- **A path no steps lead to, which ends at a word in one value, ends at one in
every value of the type** that has the same variants on the way. The path is not of
a part past a storage's words, unless steps lead to no value that has it. -/
theorem unled_word (cover : StepsCover σ tc placeTy) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc) :
    ∀ (size : Nat) (path : Path) {t : σ.Ty} {T : Ty} {a b c d : Owned} {n m : Nat}, path.length ≤ size →
    placeTy t = some T → fitsF tc n T a [] = true → fitsF tc m T b [] = true →
    (∀ x y, path = x ++ y → y ≠ [] → tagsIn b x = tagsIn a x) →
    a.at? path = some c → c.isInt 64 false = true → b.at? path = some d →
    (∀ u, ¬ TypeLeads σ (tagsIn a) t path u) →
    (∀ x k, path = x ++ [k] → Layout.slots ≤ k → ∀ u, ¬ TypeLeads σ (tagsIn a) t x u) → d.isInt 64 false = true := by
  intro size
  induction size with
  | zero =>
    intro path t T a b c d n m le _ _ _ _ _ _ _ unled _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp le)
    exact (unled t (.nil _ _)).elim
  | succ size ih =>
    intro path t T a b c d n m le known left right tags at_ int at' unled table
    cases path with
    | nil => exact (unled t (.nil _ _)).elim
    | cons i rest =>
    have top : ∀ w : Owned, tagsIn w [] = w.tag? := fun w => by simp [tagsIn, Owned.at?]
    rcases step_or_word cover law known left at_ int with ⟨p, q, u, eq, step⟩ | ⟨rfl, past⟩ | word
    · have ne := typeStep_ne_nil step
      rw [eq] at at_ at' le
      rw [ov_at?_append] at at_ at'
      obtain ⟨a', hereA, thereA⟩ := Option.bind_eq_some_iff.mp at_
      obtain ⟨b', hereB, thereB⟩ := Option.bind_eq_some_iff.mp at'
      have same : b.tag? = a.tag? := by
        rw [← top, ← top]
        exact tags [] _ rfl (List.cons_ne_nil _ _)
      have wayA : TypeLeads σ (tagsIn a) t p u := by
        simpa using TypeLeads.cons (tags := tagsIn a) (ty := t) p [] u u (by rw [top]; exact step) (.nil _ _)
      have wayB : TypeLeads σ (tagsIn b) t p u := by
        simpa using TypeLeads.cons (tags := tagsIn b) (ty := t) p [] u u (by rw [top, same]; exact step) (.nil _ _)
      obtain ⟨U, _, typeA, fitA⟩ := led_fits within law wayA known left hereA
      obtain ⟨V, _, typeB, fitB⟩ := led_fits within law wayB known right hereB
      obtain rfl : U = V := Option.some.inj (typeA.symm.trans typeB)
      have on : ∀ {x : Path} {z : σ.Ty}, TypeLeads σ (tagsIn a') u x z → TypeLeads σ (tagsIn a) t (p ++ x) z := by
        intro x z way
        refine .cons p x u z (by rw [top]; exact step) ?_
        rw [tagsIn_below hereA]
        exact way
      refine ih q ?_ typeA fitA fitB ?_ thereA int thereB ?_ ?_
      · have pos := List.length_pos_iff.mpr ne
        rw [List.length_append] at le
        omega
      · intro x y split nonempty
        rw [← congrFun (tagsIn_below hereA) x, ← congrFun (tagsIn_below hereB) x]
        exact tags (p ++ x) y (by rw [eq, split, List.append_assoc]) nonempty
      · exact fun z way => unled z (by rw [eq]; exact on way)
      · intro x k split past z way
        exact table (p ++ x) k (by rw [eq, split, List.append_assoc]) past z (on way)
    · exact (table [] i rfl past t (.nil _ _)).elim
    · exact word m b d right at'

end Kernel.WaysKept
