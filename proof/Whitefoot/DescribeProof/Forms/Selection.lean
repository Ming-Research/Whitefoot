import Whitefoot.DescribeProof.Forms.Acts
import Whitefoot.StateProof.Bounds.Contents

/-!
# The arm a selection enters (part L8, #2122)

A row dispatches on a value by the heads of a match's arms (`selectArm`), and an
edge states what its arm's pattern says of the value (`State.arm`): that it holds
the variant or equals the literal, or, for the `else` arm, neither of any arm
before. `PatternSays` is that statement of a value. The arm a row enters says it
(`selected_says`), so the edge's act is taken there (`taken_selected`).
-/

namespace Kernel

namespace FormsProof

open StateProof

variable {σ : StateSetting}

/-! ## What a pattern says of a value -/

/-- The pattern says that the value `v` of the type `ty` is of its arm, or, with
`one` false, that it is not. -/
def PatternSays (σ : StateSetting) (ty : σ.Ty) (v : Owned) (one : Bool) : ArmPattern → Prop
  | .variant name => ∃ names i tag, σ.variants ty = some names ∧ indexIn name names = some i ∧ tagOf v = some tag ∧
      (tag == i) = one
  | .literal t => ∃ bits signed x y, t = .lit bits signed y ∧ intOf v = some x ∧ decide (x = y) = one
  | .other => True

/-- The relation an arm's fact states of the scrutinee `x`. -/
def patternRel (x : Term) (one : Bool) : ArmPattern → Option Rel
  | .variant name => some (.isV x (!one) name)
  | .literal t => some (.cmp (if one then .eq else .ne) x t)
  | .other => none

/-- What a pattern says of a value holds in every frame that has the value. -/
theorem says_holds {f : RelFrame σ.toRelSetting} {x : String} {e : RootEntry σ.toRelSetting} (bound : f.bound = [])
    (found : f.lookup x = some e) {v : Owned} (held : e.held = .owned v) {one : Bool} {p : ArmPattern} {r : Rel}
    (says : PatternSays σ e.ty v one p) (rel : patternRel (.name x) one p = some r) :
    evalRel σ.toRelSetting f r = some true := by
  cases p with
  | variant name =>
    obtain ⟨names, i, tag, variants, index, tagged, is⟩ := says
    cases rel
    cases v <;> cases tagged
    have none_ : List.lookup x f.bound = none := by rw [bound]; rfl
    subst is
    simp only [evalRel, variantOperand, holdsVariant, Term.isRow, readAt, none_, found, variants, held, Cursor.value?,
      Owned.tag?, index, Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.map_some]
    rcases Decidable.em (tag = i) with same | other
    · simp [beq_iff_eq.2 same]
    · simp [beq_eq_false_iff_ne.2 other, bne]
  | literal t =>
    obtain ⟨bits, signed, a, b, rfl, value, is⟩ := says
    cases rel
    cases v <;> cases value
    have left : evalVal σ.toRelSetting f (.name x) = some (.int a) := by
      rw [StateProof.Bounds.evalVal_name bound found, held]
      rfl
    have right : evalVal σ.toRelSetting f (.lit bits signed b) = some (.int b) := by simp [evalVal]
    subst is
    by_cases same : a = b
    · subst same
      simp [evalRel, left, right, Cmp.eval]
    · simp [evalRel, left, right, Cmp.eval, same]
  | other => cases rel

/-- A fact an arm's edge adds is what its pattern says, or, for the `else` arm,
what a pattern before it does not. -/
theorem arm_facts {st : State σ} {s site : String} {pats : List ArmPattern} {k : Nat} {p : ArmPattern}
    (pattern : pats[k]? = some p) {fact : Fact} (mem : fact ∈ (st.arm s pats k site).facts) :
    fact ∈ st.facts ∨ ∃ r, fact.stated = .rel r ∧ (patternRel (.name (st.canon s)) true p = some r ∨
      p = .other ∧ ∃ q ∈ pats.take k, patternRel (.name (st.canon s)) false q = some r) := by
  have added : ∀ {t : State σ} {id : String} {r : Rel} {src : FactSource}, fact ∈ (t.addFact id [] (.rel r) src).facts →
      fact ∈ t.facts ∨ fact.stated = .rel r := by
    intro t id r src mem
    unfold State.addFact at mem
    split at mem
    · exact .inl mem
    · rcases List.mem_append.1 mem with mem | mem
      · exact .inl mem
      · exact .inr (by rw [List.mem_singleton.1 mem])
  unfold State.arm at mem
  rw [pattern] at mem
  cases p with
  | variant name => exact (added mem).imp id fun eq => ⟨_, eq, .inl rfl⟩
  | literal t => exact (added mem).imp id fun eq => ⟨_, eq, .inl rfl⟩
  | other =>
    dsimp only at mem
    suffices all : ∀ (l : List (ArmPattern × Nat)) (t : State σ) (step : State σ → ArmPattern × Nat → State σ),
        (∀ t e, fact ∈ (step t e).facts → fact ∈ t.facts ∨
          ∃ r, fact.stated = .rel r ∧ patternRel (.name (st.canon s)) false e.1 = some r) →
        fact ∈ (l.foldl step t).facts →
        fact ∈ t.facts ∨ ∃ e ∈ l, ∃ r, fact.stated = .rel r ∧ patternRel (.name (st.canon s)) false e.1 = some r by
      refine (all _ _ _ (fun t e mem => ?_) mem).elim .inl fun ⟨e, there, r, eq, rel⟩ =>
        .inr ⟨r, eq, .inr ⟨rfl, e.1, List.fst_mem_of_mem_zipIdx there, rel⟩⟩
      · obtain ⟨q, i⟩ := e
        cases q with
        | variant name => exact (added mem).imp id fun eq => ⟨_, eq, rfl⟩
        | literal t => exact (added mem).imp id fun eq => ⟨_, eq, rfl⟩
        | other => exact .inl mem
    intro l
    induction l with
    | nil => exact fun t _ _ mem => .inl mem
    | cons e l ih =>
      intro t step one mem
      rw [List.foldl_cons] at mem
      rcases ih _ step one mem with mem | ⟨e', there, rest⟩
      · exact (one t e mem).imp id fun found => ⟨e, List.mem_cons_self, found⟩
      · exact .inr ⟨e', List.mem_cons_of_mem _ there, rest⟩

/-- The act of an arm is taken where the scrutinee's value is of the arm: its
pattern says so, and for the `else` arm no pattern before it does. -/
theorem taken_selected {st : State σ} (formed : st.WellFormed = true) {s site : String} {pats : List ArmPattern}
    {k : Nat} {p : ArmPattern} (pattern : pats[k]? = some p) (value : st.isVal (st.canon s) = true)
    {ty : σ.Ty} (typed : st.tyOf (st.canon s) = some ty) {a : ArrivalAt σ} {prior : SValuation → Prop} {h : Owned}
    (holds : ∀ v, prior v → CoversUnder σ st a v → contentIn (evalAll σ v st) (st.canon s) = some (.owned h))
    (says : PatternSays σ ty h true p) (before : p = .other → ∀ q ∈ pats.take k, PatternSays σ ty h false q) :
    ActsTaken σ st [.arm s pats k site] a a prior (FromAct st (.arm s pats k site) a a prior) := by
  refine taken_here fun v prior covers => ⟨rfl, fun fact mem new => ?_⟩
  obtain ⟨e, found, held, type⟩ := value_entry formed v a.entry a.store a.history value (holds v prior covers)
  rw [typed] at type
  cases type
  rcases arm_facts pattern mem with old | ⟨r, eq, rel | ⟨other, q, there, rel⟩⟩
  · have := List.all_eq_true.1 new fact old
    simp at this
  · rw [eq]
    exact says_holds rfl found held says rel
  · rw [eq]
    exact says_holds rfl found held (before other q there) rel

/-! ## The arm a row enters -/

/-- The pattern of an arm, as the edges of a match read it. -/
def patternOf (prm : RowParams) (src : Source) (a : Tree) : Option ArmPattern :=
  match a.kids with
  | .leaf t :: _ =>
    if t.shape == .upper then some (ArmPattern.variant t.text)
    else if t.text == "else" then some ArmPattern.other
    else if t.shape == .lower then
      match prm.constant src t.text with
      | some (.int bits signed z) => some (ArmPattern.literal (.lit bits signed z))
      | _ => none
    else
      match literalValue t with
      | .ok (.int bits signed z) => some (ArmPattern.literal (.lit bits signed z))
      | _ => none
  | _ => none

/-- What a list's elements all give, with the element each came from. -/
theorem mapM_zip {α β : Type} {g : α → Option β} : ∀ {l : List α} {bs : List β}, l.mapM g = some bs →
    ∃ zs : List (α × β), l = zs.map Prod.fst ∧ bs = zs.map Prod.snd ∧ ∀ z ∈ zs, g z.1 = some z.2
  | [], bs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, fun _ mem => nomatch mem⟩
  | x :: l, bs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, first, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys, rest, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨zs, rfl, rfl, each⟩ := mapM_zip rest
    refine ⟨(x, y) :: zs, rfl, rfl, fun z mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact first
    · exact each z mem

theorem mapM_at {α β : Type} {g : α → Option β} {l : List α} {bs : List β} (h : l.mapM g = some bs) (k : Nat) :
    (∀ x, l[k]? = some x → ∃ y, bs[k]? = some y ∧ g x = some y) ∧
      ∀ y, bs[k]? = some y → ∃ x, l[k]? = some x ∧ g x = some y := by
  obtain ⟨zs, rfl, rfl, each⟩ := mapM_zip h
  simp only [List.getElem?_map, Option.map_eq_some_iff]
  exact ⟨fun x ⟨z, at_, eq⟩ => ⟨z.2, ⟨z, at_, rfl⟩, eq ▸ each z (List.mem_of_getElem? at_)⟩,
    fun y ⟨z, at_, eq⟩ => ⟨z.1, ⟨z, at_, rfl⟩, eq ▸ each z (List.mem_of_getElem? at_)⟩⟩

theorem headed_mem {α : Type} {l : List α} {i : Nat} {a : α} :
    (i, a) ∈ (List.range l.length).zip l ↔ l[i]? = some a := by
  constructor
  · intro mem
    obtain ⟨n, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨first, second⟩ := List.getElem?_zip_eq_some.1 at_
    obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.1 first
    rw [List.getElem_range] at eq
    dsimp only at eq
    subst eq
    exact second
  · intro at_
    obtain ⟨short, _⟩ := List.getElem?_eq_some_iff.1 at_
    exact List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2
      ⟨List.getElem?_eq_some_iff.2 ⟨by simpa using short, List.getElem_range _⟩, at_⟩)

/-- What a selection asks of the value it dispatches on: each variant arm's tag
is that of its variant in the value's type, the value has a tag where an arm
the rows know names a variant and is an integer where one names an integer, and
an arm headed by the word `else` names no variant. -/
structure SelectsArm (σ : StateSetting) (prm : RowParams) (src : Source) (arms : List Tree) (ty : σ.Ty) (v : Owned) :
    Prop where
  variants : ∀ a ∈ arms, ∀ t rest, a.kids = .leaf t :: rest → t.shape = .upper → ∀ tag fields,
    prm.arm src a = some (tag, fields) → (σ.variants ty).bind (indexIn t.text) = some tag
  tagged : ∀ a ∈ arms, ∀ t x, patternOf prm src a = some (.variant t) → prm.arm src a = some x →
    (tagOf v).isSome = true
  integer : ∀ a ∈ arms, ∀ t, patternOf prm src a = some (.literal t) → (intOf v).isSome = true
  other : ∀ a ∈ arms, ∀ t rest, a.kids = .leaf t :: rest → t.text = "else" → t.shape ≠ .upper

/-- The arm a row enters says what its edge states of the value, and for the
`else` arm no arm before it does; the rows know the variant it names, if it names
one. -/
theorem selected_says {prm : RowParams} {src : Source} {arms : List Tree} {pats : List ArmPattern} {ty : σ.Ty}
    {v : Owned} {k : Nat} (made : arms.mapM (patternOf prm src) = some pats) (fits : SelectsArm σ prm src arms ty v)
    (sel : selectArm prm src arms v = .ok k) :
    ∃ a p, arms[k]? = some a ∧ pats[k]? = some p ∧ patternOf prm src a = some p ∧ PatternSays σ ty v true p ∧
      (p = .other → ∀ q ∈ pats.take k, PatternSays σ ty v false q) ∧
      ∀ name, p = .variant name → ∃ x, prm.arm src a = some x := by
  unfold selectArm at sel
  dsimp only at sel
  split at sel
  · next r hit =>
    subst sel
    obtain ⟨⟨i, a⟩, mem, eq⟩ := List.exists_of_findSome?_eq_some hit
    have at_ := headed_mem.1 mem
    have there := List.mem_of_getElem? at_
    obtain ⟨p, patAt, pattern⟩ := (mapM_at made i).1 a at_
    have known := pattern
    unfold patternOf at known
    dsimp only at eq
    cases kids : a.kids with
    | nil => rw [kids] at eq; cases eq
    | cons first rest =>
      cases first with
      | node => rw [kids] at eq; cases eq
      | leaf t =>
        rw [kids] at eq known
        dsimp only at eq known
        by_cases upper : (t.shape == .upper) = true
        · rw [ite_eq_left upper] at eq known
          cases known
          cases armed : prm.arm src a with
          | none => rw [armed] at eq; cases eq
          | some x =>
            obtain ⟨tag, fields⟩ := x
            cases tags : tagOf v with
            | none => rw [armed, tags] at eq; cases eq
            | some vt =>
              rw [armed, tags] at eq
              dsimp only at eq
              split at eq
              · next same =>
                cases eq
                obtain ⟨names, variants, index⟩ := Option.bind_eq_some_iff.1
                  (fits.variants a there t rest kids (eq_of_beq upper) tag fields armed)
                exact ⟨a, _, at_, patAt, pattern, ⟨names, tag, vt, variants, index, tags,
                  by rw [← eq_of_beq same]; exact beq_self_eq_true _⟩, (fun no => nomatch no), fun _ _ => ⟨_, armed⟩⟩
              · cases eq
        · rw [ite_eq_right upper] at eq known
          by_cases word : (t.text == "else") = true
          · rw [ite_eq_left word] at eq
            cases eq
          · rw [ite_eq_right word] at eq known
            by_cases lower : (t.shape == .lower) = true
            · rw [ite_eq_left lower] at eq known
              split at known
              · next bits signed z constant =>
                cases known
                rw [constant] at eq
                cases value : intOf v with
                | none => rw [value] at eq; cases eq
                | some x =>
                  rw [value] at eq
                  dsimp only at eq
                  by_cases same : (intOf (.int bits signed z) == some x) = true
                  · rw [ite_eq_left same] at eq
                    cases eq
                    exact ⟨a, _, at_, patAt, pattern, ⟨bits, signed, x, z, rfl, value,
                      decide_eq_true (Option.some.inj (eq_of_beq same)).symm⟩, (fun no => nomatch no), fun _ no => nomatch no⟩
                  · rw [ite_eq_right same] at eq
                    cases eq
              · cases known
            · rw [ite_eq_right lower] at eq known
              split at known
              · next bits signed z literal =>
                cases known
                rw [literal] at eq
                cases value : intOf v with
                | none => rw [value] at eq; cases eq
                | some x =>
                  rw [value] at eq
                  dsimp only at eq
                  by_cases same : (intOf (.int bits signed z) == some x) = true
                  · rw [ite_eq_left same] at eq
                    cases eq
                    exact ⟨a, _, at_, patAt, pattern, ⟨bits, signed, x, z, rfl, value,
                      decide_eq_true (Option.some.inj (eq_of_beq same)).symm⟩, (fun no => nomatch no), fun _ no => nomatch no⟩
                  · rw [ite_eq_right same] at eq
                    cases eq
              · cases known
  · next none_ =>
    split at sel
    · next i a found =>
      cases sel
      have at_ := headed_mem.1 (List.mem_of_find?_eq_some found)
      have there := List.mem_of_getElem? at_
      have word := List.find?_some found
      dsimp only at word
      obtain ⟨p, patAt, pattern⟩ := (mapM_at made k).1 a at_
      have is : p = .other := by
        unfold patternOf at pattern
        cases kids : a.kids with
        | nil => rw [kids] at pattern; cases pattern
        | cons first rest =>
          cases first with
          | node => rw [kids] at pattern; cases pattern
          | leaf t =>
            rw [kids] at pattern word
            have word : t.text = "else" := Option.some.inj (eq_of_beq word)
            have upper : ¬ (t.shape == .upper) = true := fun up => fits.other a there t rest kids word (eq_of_beq up)
            dsimp only at pattern
            rw [ite_eq_right upper, ite_eq_left (beq_iff_eq.2 word)] at pattern
            exact (Option.some.inj pattern).symm
      subst is
      refine ⟨a, _, at_, patAt, pattern, trivial, fun _ q earlier => ?_, fun _ no => nomatch no⟩
      obtain ⟨j, atq⟩ := List.getElem?_of_mem earlier
      rw [List.getElem?_take] at atq
      split at atq
      · obtain ⟨b, atb, pattern⟩ := (mapM_at made j).2 q atq
        have away := List.findSome?_eq_none_iff.1 none_ (j, b) (headed_mem.2 atb)
        have there := List.mem_of_getElem? atb
        have known := pattern
        unfold patternOf at known
        dsimp only at away
        cases kids : b.kids with
        | nil => rw [kids] at known; cases known
        | cons first rest =>
          cases first with
          | node => rw [kids] at known; cases known
          | leaf t =>
            rw [kids] at away known
            dsimp only at away known
            by_cases upper : (t.shape == .upper) = true
            · rw [ite_eq_left upper] at away known
              cases known
              cases armed : prm.arm src b with
              | none => rw [armed] at away; cases away
              | some x =>
                obtain ⟨vt, tags⟩ := Option.isSome_iff_exists.1 (fits.tagged b there _ x pattern armed)
                obtain ⟨tag, fields⟩ := x
                rw [armed, tags] at away
                dsimp only at away
                split at away
                · cases away
                · next other =>
                  obtain ⟨names, variants, index⟩ := Option.bind_eq_some_iff.1
                    (fits.variants b there t rest kids (eq_of_beq upper) tag fields armed)
                  exact ⟨names, tag, vt, variants, index, tags, by
                    refine beq_eq_false_iff_ne.2 fun same => other ?_
                    rw [same]
                    exact beq_self_eq_true _⟩
            · rw [ite_eq_right upper] at away known
              by_cases word : (t.text == "else") = true
              · rw [ite_eq_left word] at known
                cases known
                trivial
              · rw [ite_eq_right word] at away known
                by_cases lower : (t.shape == .lower) = true
                · rw [ite_eq_left lower] at away known
                  split at known
                  · next bits signed z constant =>
                    cases known
                    obtain ⟨x, value⟩ := Option.isSome_iff_exists.1 (fits.integer b there _ pattern)
                    rw [constant, value] at away
                    dsimp only at away
                    by_cases other : (intOf (.int bits signed z) == some x) = true
                    · rw [ite_eq_left other] at away
                      cases away
                    · exact ⟨bits, signed, x, z, rfl, value, decide_eq_false fun same => other (by
                        rw [same]
                        exact beq_self_eq_true _)⟩
                  · cases known
                · rw [ite_eq_right lower] at away known
                  split at known
                  · next bits signed z literal =>
                    cases known
                    obtain ⟨x, value⟩ := Option.isSome_iff_exists.1 (fits.integer b there _ pattern)
                    rw [literal, value] at away
                    dsimp only at away
                    by_cases other : (intOf (.int bits signed z) == some x) = true
                    · rw [ite_eq_left other] at away
                      cases away
                    · exact ⟨bits, signed, x, z, rfl, value, decide_eq_false fun same => other (by
                        rw [same]
                        exact beq_self_eq_true _)⟩
                  · cases known
      · cases atq
    · cases sel

end FormsProof

end Kernel
