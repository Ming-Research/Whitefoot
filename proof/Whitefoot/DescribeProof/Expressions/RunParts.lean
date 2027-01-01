module

public import Whitefoot.DescribeProof.Expressions.RowsRan
public import Whitefoot.DescribeProof.Expressions.RunTaken

/-!
# The acts of a run and where its walk may stop (part L8, #2200)

The acts of a run are its base's, both endpoints' and one or two that form it (`RunForm`,
`run_cases`). The walk of a base that ends in a subscript past the elements of a run has
no act of its own that is undefined: the act that forms the run uses that place, after the
endpoints' acts, which name nothing the place is read by (`Evaluated.bind_late`). What the
row does where the endpoints are evaluated needs of the forming acts is `RunAsks`.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-! ## The acts -/

/-- The acts that form a run, from what its source says of the base (`runActs`). -/
inductive RunForm (rd : ActReads σ) (name : String) (run : RunBorrow) (made : RunSource) (lo hi : String) (ty : σ.Ty) :
    List (Act σ) → Prop
  | known (root : String) (path : SPath) : made.place = some (root, path) →
      RunForm rd name run made lo hi ty
        [.formRange name (name ++ " length") root path ty (.interval made.mode lo hi made.parent)
          (.sub (.name hi) (.name lo))]
  | part (parent : String) : made.place = none → made.parent = some parent → made.below = [] →
      RunForm rd name run made lo hi ty
        [.slice name (name ++ " length") parent made.mode lo hi ty (.sub (.name hi) (.name lo))]
  | below (parent : String) (baseTy : σ.Ty) : made.place = none → made.parent = some parent → made.below ≠ [] →
      rd.exprTy (borrowOf run.base) = some baseTy →
      RunForm rd name run made lo hi ty
        [.refPart (name ++ " base") parent made.below baseTy,
          .slice name (name ++ " length") (name ++ " base") made.mode lo hi ty (.sub (.name hi) (.name lo))]

theorem RunForm.rootless {rd : ActReads σ} {name : String} {run : RunBorrow} {made : RunSource} {lo hi : String}
    {ty : σ.Ty} {form : List (Act σ)} (h : RunForm rd name run made lo hi ty form) : Formed.Rootless form := by
  cases h with
  | known => exact Formed.rootless_one rfl
  | part => exact Formed.rootless_one rfl
  | below => exact Formed.rootless_cons rfl (Formed.rootless_one rfl)

theorem RunForm.rowFree {rd : ActReads σ} {name : String} {run : RunBorrow} {made : RunSource} {lo hi : String}
    {ty : σ.Ty} {form : List (Act σ)} (h : RunForm rd name run made lo hi ty form) : DescribeProof.RowFree form := by
  cases h with
  | known => exact DescribeProof.rowFree_one rfl
  | part => exact DescribeProof.rowFree_one rfl
  | below => exact DescribeProof.rowFree_append (xs := [_]) (DescribeProof.rowFree_one rfl) (DescribeProof.rowFree_one rfl)

/-- The acts of a run, part by part: its base's, its endpoints' and those that form it. -/
structure RunActsOf (rd : ActReads σ) (name : String) (fuel : Nat) (run : RunBorrow) (e : Tree) (bs : List (Act σ))
    (q : PlaceAt) (ls : List (Act σ)) (lo : String) (us : List (Act σ)) (hi : String) (ty : σ.Ty) (made : RunSource)
    (form : List (Act σ)) : Prop where
  base : placeActs rd name fuel run.base = some (bs, q)
  lower : atomActs rd (name ++ " lower") fuel run.lo = some (ls, lo)
  upper : atomActs rd (name ++ " upper") fuel run.hi = some (us, hi)
  type : rd.exprTy e = some ty
  source : runSource rd run q ty = some made
  forms : RunForm rd name run made lo hi ty form

theorem run_cases {rd : ActReads σ} {name : String} {fuel : Nat} {run : RunBorrow} {e : Tree} {acts : List (Act σ)}
    {made : RunSource} (found : runActs rd name (fuel + 1) run e = some (acts, made)) :
    ∃ bs q ls lo us hi ty form, RunActsOf rd name fuel run e bs q ls lo us hi ty made form ∧
      acts = bs ++ ls ++ us ++ form := by
  unfold runActs at found
  obtain ⟨⟨bs, q⟩, base, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨⟨ls, lo⟩, lower, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨⟨us, hi⟩, upper, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨ty, type, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨src, source, found⟩ := Option.bind_eq_some_iff.1 found
  cases place : src.place with
  | some rp =>
    obtain ⟨root, path⟩ := rp
    simp only [place] at found
    obtain ⟨form, forms, found⟩ := Option.bind_eq_some_iff.1 found
    cases forms
    cases found
    exact ⟨bs, q, ls, lo, us, hi, ty, _, ⟨base, lower, upper, type, source, .known root path place⟩, rfl⟩
  | none =>
    cases parent : src.parent with
    | none =>
      simp only [place, parent] at found
      obtain ⟨form, forms, found⟩ := Option.bind_eq_some_iff.1 found
      cases forms
    | some ref =>
      simp only [place, parent] at found
      by_cases empty : src.below.isEmpty = true
      · rw [ite_eq_left empty] at found
        obtain ⟨form, forms, found⟩ := Option.bind_eq_some_iff.1 found
        cases forms
        cases found
        exact ⟨bs, q, ls, lo, us, hi, ty, _, ⟨base, lower, upper, type, source,
          .part ref place parent (List.isEmpty_iff.1 empty)⟩, rfl⟩
      · rw [ite_eq_right empty] at found
        obtain ⟨form, forms, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨baseTy, typed, forms⟩ := Option.map_eq_some_iff.1 forms
        cases forms
        cases found
        exact ⟨bs, q, ls, lo, us, hi, ty, _, ⟨base, lower, upper, type, source,
          .below ref baseTy place parent (fun none_ => empty (List.isEmpty_iff.2 none_)) typed⟩, rfl⟩

/-! ## Where a run's walk may stop -/

/-- The place the first of the acts that form a run uses, where it uses one. -/
def formTarget (form : List (Act σ)) : List ActPath := (form.head?.bind Act.place?).toList

/-- The acts that form a run use a place first, but where they take a part of a whole run. -/
theorem RunForm.target {rd : ActReads σ} {name : String} {run : RunBorrow} {made : RunSource} {lo hi : String}
    {ty : σ.Ty} {form : List (Act σ)} (h : RunForm rd name run made lo hi ty form)
    (steps : made.place = none → made.below ≠ []) : formTarget form ≠ [] := by
  cases h with
  | known => exact List.cons_ne_nil _ _
  | part _ none_ _ empty => exact absurd empty (steps none_)
  | below => exact List.cons_ne_nil _ _

/-- An act that only reads a place. -/
def probe (p : ActPath) : Act σ :=
  match p.base with
  | .root r => .read "" r p.path
  | .through ref => .readThrough "" ref p.path

theorem probe_place (p : ActPath) : (probe p : Act σ).place? = some p := by
  obtain ⟨base, path⟩ := p
  cases base <;> rfl

/-- A read's site is none of an operation's. -/
theorem probe_site {st : State σ} {v : SValuation} (p : ActPath) : ¬ SiteUndefined σ st v (probe p) := by
  obtain ⟨base, path⟩ := p
  rintro (⟨_, _, _, _, _, is, _⟩ | past | ⟨_, _, _, _, _, is, _⟩)
  · cases base <;> cases is
  · cases base <;> cases past
  · cases base <;> cases is

/-- A walk whose place one of the acts `form` uses, after acts `mid` that name nothing the
place's first step is read by, and then another walk. -/
theorem Evaluated.bind_late {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {α β : Type}
    {W : (α → Row Q) → Row Q} {V : α → (β → Row Q) → Row Q} {j : α → Row Q} {k : β → Row Q}
    {xs mid form more : List (Act σ)} {says : Says σ α} {says' : Says σ β} {like : α → α → Prop} {like' : β → β → Prop}
    {target' : List ActPath} {acc : List RowEvent} {st : State σ} {a : ArrivalAt σ} {held : SValuation → Prop}
    (first : Evaluated K W j xs says like (formTarget form) acc st a held)
    (apart : ∀ p ∈ formTarget form, ∀ b ∈ mid, ∀ n ∈ p.namesTo 1, b.gives n = false)
    (second : ∀ events x y b out, ActsTaken σ st xs a b held out → K.Left acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder σ (st.applyAll xs) b v → says (st.applyAll xs) b v x) → like x y →
      K.Stands (j y) (acc ++ events) (st.applyAll xs) b →
      Evaluated K (V x) k (mid ++ (form ++ more)) says' like' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated K (fun k => W fun x => V x k) k (xs ++ (mid ++ (form ++ more))) says' like' target' acc st a held := by
  cases first with
  | gives events x y b out walk taken left value alike row =>
    exact Evaluated.bind (says := says) (like := like) (j := j)
      (.gives events x y b out walk taken left value alike row) second
  | stops why walk undefined =>
    refine .stops why (K.bind_stops walk) fun owner => ?_
    rcases undefined owner with ⟨pre, rest, one, post, a1, out, rfl, taken, site⟩ | ⟨pre, rest, a1, out, rfl, taken, some_, site⟩
    · exact .inl ⟨pre, rest, one, post ++ (mid ++ (form ++ more)), a1, out, by simp, taken, site⟩
    · cases form with
      | nil => exact absurd rfl some_
      | cons one tl =>
        cases place : one.place? with
        | none => exact absurd (by simp [formTarget, place]) some_
        | some p =>
          have mem : p ∈ formTarget (one :: tl) := by simp [formTarget, place]
          refine .inl ⟨pre, rest ++ mid, one, tl ++ more, a1, out, by simp, taken, fun v holds covers => ?_⟩
          rcases site v holds covers (probe p) p mem (probe_place p) with ⟨_, now⟩ | ⟨names, past, ended, others⟩
          · exact absurd now (probe_site p)
          · obtain ⟨p', i, tail, es, z, at_, path, is, runs⟩ := past
            rw [probe_place] at at_
            cases at_
            refine .inr ⟨names, ⟨p, i, tail, es, z, place, path, is, runs⟩, ended, fun b hb n hn => ?_⟩
            rcases List.mem_append.1 hb with hb | hb
            · exact others b hb n hn
            · exact apart p mem b hb n (by rw [← is]; exact hn)

/-- An act among those that form a run is undefined where the acts before it lead. -/
def FormStops (st : State σ) (form : List (Act σ)) (a : ArrivalAt σ) (held : SValuation → Prop) : Prop :=
  ∃ pre one post b out, form = pre ++ one :: post ∧ ActsTaken σ st pre a b held out ∧
    ∀ v, out v → CoversUnder σ (st.applyAll pre) b v → SiteUndefined σ (st.applyAll pre) v one

theorem FormStops.walk {α : Type} {st : State σ} {form : List (Act σ)} {a : ArrivalAt σ} {held : SValuation → Prop}
    (h : FormStops st form a held) (more : List (Act σ)) {leaves : List RowEvent → ArrivalAt σ → Prop}
    {says : ArrivalAt σ → SValuation → α → Prop} {target : List ActPath} (why : String) :
    WalkTaken st (form ++ more) a held leaves says target (.stops why) := by
  obtain ⟨pre, one, post, b, out, rfl, taken, site⟩ := h
  have whole : pre ++ one :: post ++ more = pre ++ one :: (post ++ more) := by simp
  rw [whole]
  exact forming_stops taken site why

/-- The acts that form a run give their name the run the row made. -/
def RunFormed (st : State σ) (form : List (Act σ)) (name : String) (run : Held) (a : ArrivalAt σ)
    (held : SValuation → Prop) : Prop :=
  (st.applyAll form).roots = st.roots ∧ ∃ last, ActsTaken σ st form a a held last ∧
    ∀ w, last w → CoversUnder σ (st.applyAll form) a w →
      contentIn (evalAll σ w (st.applyAll form)) ((st.applyAll form).canon name) = some run

/-- What the row's step from a base and two endpoints to a run needs of the acts that form
it: one is undefined where the endpoints are reversed or go past the parent run, and
otherwise they name the run the row makes. -/
structure RunAsks (sub? : Option Subscript) (st : State σ) (form : List (Act σ)) (name : String) (a : ArrivalAt σ)
    (held : SValuation → Prop) (base : Held) (z u : Int) : Prop where
  low : u.toNat < z.toNat → FormStops st form a held
  past : ∀ b es keys, base = .range b es keys → z.toNat ≤ u.toNat → es.length < u.toNat → FormStops st form a held
  formed : ∀ run, z.toNat ≤ u.toNat → RunMade sub? a.store z u base run → RunFormed st form name run a held

section Formation

variable {rd : ActReads σ} {name lo hi : String} {run : RunBorrow} {made : RunSource}
  {ty : σ.Ty} {form : List (Act σ)} {st : State σ} {a : ArrivalAt σ} {held : SValuation → Prop}

/-- A temporary produced at this occurrence, before the consuming
length read. No validity premise for a later holder is needed. -/
theorem RunForm.counted (forms : RunForm rd name run made lo hi ty form)
    (laws : StateLaws σ) (well : st.WellFormed = true) (formed : st.actsFormed form = true)
    {b : ArrivalAt σ} {out : SValuation → Prop} (taken : ActsTaken σ st form a b held out)
    {w : SValuation} (holds : out w) : CountedValue (st.applyAll form) w name := by
  have after := acts_wellFormed laws well formed
  cases forms with
  | known =>
    exact counted_output taken (fun _ step =>
      counted_formRange laws (Bool.and_eq_true_iff.1 formed).1 step after) holds
  | part =>
    exact counted_output taken (fun _ step =>
      counted_slice laws (Bool.and_eq_true_iff.1 formed).1 step after) holds
  | below parent baseTy _ _ _ _ =>
    obtain ⟨_, _, _, last⟩ := taken_split
      [.refPart (name ++ " base") parent made.below baseTy] taken
    exact counted_output last (fun _ step =>
      counted_slice laws (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 formed).2).1 step after) holds

/-- A later read of the temporary uses the very node whose extent was
checked at formation, even when intervening operands consumed bindings. -/
theorem runActs_counted (laws : StateLaws σ) {fuel : Nat} {e : Tree} {acts rest : List (Act σ)}
    (found : runActs rd name fuel run e = some (acts, made))
    (well : st.WellFormed = true) (formed : st.actsFormed (acts ++ rest) = true)
    {b : ArrivalAt σ} {out : SValuation → Prop} (taken : ActsTaken σ st (acts ++ rest) a b held out)
    {w : SValuation} (holds : out w) {h : Held}
    (value : contentIn (evalAll σ w (st.applyAll (acts ++ rest))) ((st.applyAll (acts ++ rest)).canon name) =
      some h) : h.counted := by
  cases fuel with
  | zero => unfold runActs at found; cases found
  | succ fuel =>
    obtain ⟨bs, _, ls, _, us, _, _, forms, parts, rfl⟩ := run_cases found
    obtain ⟨_, mid, prefixTaken, suffixTaken⟩ := taken_split (bs ++ ls ++ us ++ forms) taken
    obtain ⟨_, _, _, madeTaken⟩ := taken_split (bs ++ ls ++ us) prefixTaken
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨before, later⟩ := formed
    have atRun := acts_wellFormed laws well before
    have atRead := acts_wellFormed laws atRun later
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at before
    have atEnd := acts_wellFormed laws well before.1
    rw [State.applyAll_append] at value
    have first : ∀ v, mid v → CountedValue (st.applyAll (bs ++ ls ++ us ++ forms)) v name := by
      rw [State.applyAll_append]
      exact fun _ hv => parts.forms.counted laws atEnd before.2 madeTaken hv
    obtain ⟨val, result, content, count⟩ := counted_later laws atRun later suffixTaken first holds
    rw [canon_of_has atRead (has_of_isVal val), content] at value
    cases value
    exact count

/-- A projection and the interval that follows it introduce names only. -/
theorem RunForm.roots (forms : RunForm rd name run made lo hi ty form) (s : State σ) :
    (s.applyAll form).roots = s.roots := by
  cases forms with
  | known root path =>
    simp only [State.applyAll, List.foldl_cons, List.foldl_nil, State.perform, State.formRange]
    split
    · rfl
    · simp only [addFact_roots, addValue_roots]
  | part =>
    simp only [State.applyAll, List.foldl_cons, List.foldl_nil, State.perform, State.slice,
      addFact_roots, addValue_roots]
  | below =>
    simp only [State.applyAll, List.foldl_cons, List.foldl_nil, State.perform, State.refPart, State.slice,
      addFact_roots, addValue_roots]

/-- Use the last act's name in the state reached after the optional projection. -/
theorem RunForm.finish (forms : RunForm rd name run made lo hi ty form)
    {pre : List (Act σ)} {last : Act σ} {mid : SValuation → Prop} {result : Held}
    (split_ : form = pre ++ [last]) (taken : ActsTaken σ st pre a a held mid)
    (named : RunNamed (st.applyAll pre) last name result a mid) :
    RunFormed st form name result a held := by
  obtain ⟨out, step, says⟩ := named
  refine ⟨forms.roots st, out, ?_, ?_⟩
  · rw [split_]
    exact taken.append step
  · rw [split_, State.applyAll_append]
    exact fun w hw _ => says w hw

/-- An act cannot introduce compatible outputs when no input is covered.
The empty prefix still has its original constraint. -/
private theorem uncovered_acts (acts : List (Act σ))
    (empty : ¬ ∃ v, held v ∧ CoversUnder σ st a v) :
    ∃ out, ActsTaken σ st acts a a held out ∧ ¬ ∃ w, out w ∧ CoversUnder σ (st.applyAll acts) a w := by
  induction acts generalizing st held with
  | nil => exact ⟨held, .nil _ _ _, empty⟩
  | cons act rest ih =>
    have noNext : ¬ ∃ w, FromAct st act a a held w ∧ CoversUnder σ (st.perform act) a w := by
      rintro ⟨_, ⟨v, _, hv, cv, _⟩, _⟩
      exact empty ⟨v, hv, cv⟩
    obtain ⟨out, taken, none_⟩ := ih noNext
    exact ⟨out, .cons st act rest a a a held out (fun v hv cv => (empty ⟨v, hv, cv⟩).elim) taken, none_⟩

/-- At a cut without a compatible valuation the walk needs no claim
about which parent the base holds. Every formation has a first act. -/
theorem RunForm.uncovered (forms : RunForm rd name run made lo hi ty form)
    (empty : ¬ ∃ v, held v ∧ CoversUnder σ st a v) (sub : Option Subscript) (base : Held) (z u : Int) :
    RunAsks sub st form name a held base z u := by
  have stop : FormStops st form a held := by
    obtain ⟨head, tail, eq⟩ : ∃ head tail, form = head :: tail := by
      cases forms <;> exact ⟨_, _, rfl⟩
    exact ⟨[], head, tail, a, held, eq, .nil _ _ _, fun v hv cv => (empty ⟨v, hv, cv⟩).elim⟩
  obtain ⟨out, taken, none_⟩ := uncovered_acts form empty
  exact ⟨fun _ => stop, fun _ _ _ _ _ _ => stop, fun _ _ _ =>
    ⟨forms.roots st, out, taken, fun w hw cw => (none_ ⟨w, hw, cw⟩).elim⟩⟩

end Formation

end DescribeProof
end Kernel
