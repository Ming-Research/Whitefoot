module

public import Whitefoot.TypeProof.Storage
public import Whitefoot.TypeProof.TypingState
public import Whitefoot.ViewsTyped

/-!
# A reference's type, from the judgment of what forms it

An argument [TYPE-5], a formation [TYPE-8] and a binder of a selection through a
reference [OWN-13] each have a mode and type that chapter 6 gives the source.
Where it agrees with the one of the parameter or the variable, chapter 7's
types of the place and the variable agree (`tyAgrees`).
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

variable {T : Type} [DecidableEq T] {tc : TypeCells T}

/-! ## One argument -/

/-- Whether an argument has a parameter's mode and a type it takes. -/
def ArgFits (tc : TypeCells T) (b : Body T) (a : Arg T) (t : T) (mode : BindMode) : Prop :=
  match a, mode with
  | .ref p, .ref => ∃ u, b.placeTy tc p = some u ∧ tyAgrees tc p u t = true
  | .own l, .own => ∀ p sp u, l = .use p sp → b.placeTy tc p = some u → u = t
  | _, _ => False

theorem agreed_fits {ty : Ty → T} (cells : RunCells tc ty) {b : Body T} {m n : MT} (same : m.agrees n = true) {t : T}
    {mode : BindMode} (formal : m.declares ty t mode) {a : Arg T} (actual : n.passes ty tc b a) :
    ArgFits tc b a t mode := by
  obtain ⟨readM, formal⟩ := formal
  obtain ⟨readN, actual⟩ := actual
  unfold MT.agrees at same
  rw [readM, readN] at same
  simp only [Bool.not_true, Bool.false_or] at same
  cases m with
  | unread _ => cases mode <;> exact formal.elim
  | owned u =>
    cases n with
    | unread _ => cases same
    | ref _ => cases same
    | owned v =>
      have e : u = v := (Ty.beq_iff u v).mp same
      subst e
      cases mode with
      | ref => exact formal.elim
      | own =>
        cases a with
        | ref _ => exact actual.elim
        | own l =>
          have formal : t = ty u := formal
          intro p sp w use place
          exact (actual p sp w use place).trans formal.symm
  | ref k =>
    cases n with
    | unread _ => cases same
    | owned _ => cases same
    | ref k' =>
      cases mode with
      | own => cases k <;> exact formal.elim
      | ref =>
        cases k with
        | one u =>
          cases k' with
          | run _ _ => cases same
          | one v =>
            have e : u = v := (Ty.beq_iff u v).mp same
            subst e
            cases a with
            | own _ => exact actual.elim
            | ref p =>
              have formal : t = ty u := formal
              obtain ⟨whole, place⟩ := actual
              cases selected : p.formsEntries with
              | false =>
                rw [selected] at place
                exact ⟨ty u, place, by simp [tyAgrees, whole, selected, formal]⟩
              | true =>
                rw [selected] at place
                obtain ⟨w, e, atMap, keyed, elem, view, target⟩ := place
                exact ⟨w, atMap, by simp [tyAgrees, whole, selected, formal, keyed, elem, view, target]⟩
        | run paged u =>
          cases k' with
          | one _ => cases same
          | run paged' v =>
            have both : (paged == paged' && u == v) = true := same
            obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.mp both
            have e₁ : paged = paged' := beq_iff_eq.mp e₁
            have e₂ : u = v := (Ty.beq_iff u v).mp e₂
            subst e₁
            subst e₂
            cases a with
            | own _ => exact actual.elim
            | ref p =>
              have formal : t = ty (.run paged u) := formal
              have actual : if p.formsRange then ∃ t, b.placeTy tc p = some t ∧ tc.elem t = some (ty u)
                else p.formsEntries = false ∧ b.placeTy tc p = some (ty (.run paged u)) := actual
              cases range : p.formsRange with
              | false =>
                rw [range] at actual
                obtain ⟨plain, place⟩ := actual
                exact ⟨_, place, by simp [tyAgrees, range, plain, formal]⟩
              | true =>
                rw [range] at actual
                have actual : ∃ t, b.placeTy tc p = some t ∧ tc.elem t = some (ty u) := actual
                obtain ⟨w, place, elem⟩ := actual
                refine ⟨w, place, ?_⟩
                unfold tyAgrees
                rw [range, formal, cells.entry, cells.element, elem]
                simp

/-! ## A formation and a selection -/

/-- A reference variable bound to a borrow is declared with a type the borrowed
place agrees with. -/
theorem borrow_agrees {ty : Ty → T} (cells : RunCells tc ty) {b : Body T} {r : String} {p : RPlace T}
    (h : BoundBorrow ty tc b r p) :
    ∃ t u, b.decl? r = some (t, .ref) ∧ b.placeTy tc p = some u ∧ tyAgrees tc p u t = true := by
  obtain ⟨_, _, _, declared, formed, t, _, same, place, decl, var⟩ := h
  obtain ⟨u, place, agree⟩ := agreed_fits cells same var place
  exact ⟨t, u, decl, place, agree⟩

theorem formation_typed {bodies : OwnProgram T} {fn : Nat} {ty : Ty → T} (cells : RunCells tc ty) {b : Body T}
    {r : String} {p : RPlace T} (h : (Ev.formRef r p).readFormation ty tc b)
    (other : otherTyped tc bodies fn b (.formRef r p) = true) : evTyped tc bodies fn b (.formRef r p) = true := by
  obtain ⟨t, u, decl, place, agree⟩ := borrow_agrees cells h
  have other : slotRootTyped b p = true := other
  unfold evTyped
  dsimp only
  rw [decl, place]
  dsimp only
  rw [other, agree]
  rfl

omit [DecidableEq T] in
/-- A range of a place keeps its base's type. -/
theorem range_type (b : Body T) (base : RPlace T) (t : T) (lo hi : Sym) :
    b.placeTy tc (base.extend [.range t lo hi]) = b.placeTy tc base := by
  obtain ⟨root, steps⟩ := base
  unfold Body.placeTy
  refine congrArg (Option.bind _) (funext fun u => ?_)
  show stepsTy tc u (steps ++ [.range t lo hi]) = stepsTy tc u steps
  unfold stepsTy
  rw [List.foldl_append]
  cases List.foldl (fun o x => o.bind fun u => stepTy tc u x) (some u) steps <;> rfl

theorem range_typed {bodies : OwnProgram T} {fn : Nat} {ty : Ty → T} (cells : RunCells tc ty) {b : Body T}
    {r : String} {base : RPlace T} {lo hi : Sym} (h : (Ev.formRange r base lo hi).readFormation ty tc b)
    (other : otherTyped tc bodies fn b (.formRange r base lo hi) = true) :
    evTyped tc bodies fn b (.formRange r base lo hi) = true := by
  obtain ⟨tb, whole, borrow⟩ := h
  obtain ⟨t, u, decl, place, agree⟩ := borrow_agrees cells borrow
  rw [range_type, whole] at place
  obtain rfl := Option.some.inj place
  have other : (b.placeTy tc base).all (fun t => stepsTyped tc b (base.extend [.range t lo hi])) = true := other
  rw [whole] at other
  have other : stepsTyped tc b (base.extend [.range tb lo hi]) = true := other
  unfold evTyped
  dsimp only
  rw [decl, whole]
  dsimp only
  rw [other, agree]
  rfl

theorem selection_typed {bodies : OwnProgram T} {fn : Nat} {ty : Ty → T} {b : Body T} {p : RPlace T} {v : Nat}
    {bs : List (String × Nat)} (h : (Ev.selectRef p v bs).readFormation ty tc b)
    (other : otherTyped tc bodies fn b (.selectRef p v bs) = true) :
    evTyped tc bodies fn b (.selectRef p v bs) = true := by
  obtain ⟨cx, _, _, u, _, place, binders⟩ := h
  have other : (fieldBindersFormed bs && slotRootTyped b p) = true := other
  obtain ⟨names, root⟩ := Bool.and_eq_true_iff.mp other
  have each : ∀ x ∈ bs, (match b.decl? x.1 with
      | some (t, .ref) => stepTy tc (ty u) (.payload v x.2) == some t
      | _ => false) = true := by
    rintro ⟨x, i⟩ mem
    obtain ⟨variant, field, found, t, _, cell, decl, var⟩ := binders x i mem
    have reads : t = ty found.1 := by
      unfold fieldMode at var
      cases full : fieldReads cx.inv u field (some variant) with
      | false =>
        rw [full] at var
        exact False.elim var.2
      | true =>
        rw [full] at var
        exact var.2
    have step : stepTy tc (ty u) (.payload v i) = some t := cell.trans (congrArg some reads.symm)
    dsimp only
    rw [decl]
    dsimp only
    rw [step]
    exact beq_self_eq_true _
  unfold evTyped
  dsimp only
  rw [place]
  dsimp only
  rw [names, root, Bool.true_and, Bool.true_and]
  exact List.all_eq_true.mpr each

/-! ## What typing gives a match's binders -/

open TypingState

/-- Whether a match whose scrutinee has mode and type `scrutinee` selects by a
type, through a reference or not, where the binder `x` has the mode and type of
a payload field: the form `BoundSelection` asks of a selection's binders. -/
def MatchBinder (cx : TCtx) (e : Modules.ExprW) (scrutinee : Option MT)
    (x : (String × Point × ScopeKey) × LocalTy) : Prop :=
  ∃ (u : Ty) (through : Bool) (variant field : String) (found : Ty × Bool × DeclId),
    scrutinee.bind (selection cx.inv e) = some (u, through) ∧ fieldOf cx.inv u field (some variant) = some found ∧
      x.2.mt = armMode through (fieldMode cx.inv u field (some variant) found.1)

private theorem returnsIf {α : Type} {p : Prop} [Decidable p] {yes no : TM α} {Q : α → Prop} (left : Returns yes Q)
    (right : Returns no Q) : Returns (if p then yes else no) Q := by
  split <;> assumption

private theorem runsAfter {α β : Type} {m : TM α} {f : α → TM β} {Q : β → Prop} (s : TState)
    (h : Returns (f (m.run s).1) Q) : Q ((m >>= f).run s).1 :=
  h.run _

/-- Each binder [TYPE-5] gives a type in a match is a `MatchBinder` of its
scrutinee's. -/
theorem matchTy_binds (cx : TCtx) (i : Nat) (scope : List Nat) (e : Modules.ExprW) (arms : List Modules.ArmW)
    (s : TState) :
    ∀ x ∈ ((matchTy cx i scope e arms).run s).1, MatchBinder cx e ((exprTy cx (some i) e).run s).1 x := by
  unfold matchTy
  try simp only [bind_pure]
  refine runsAfter (Q := fun ls => ∀ x ∈ ls, MatchBinder cx e ((exprTy cx (some i) e).run s).1 x) s ?_
  generalize ((exprTy cx (some i) e).run s).1 = out
  have nothing : ∀ x ∈ ([] : List ((String × Point × ScopeKey) × LocalTy)), MatchBinder cx e out x :=
    fun x hx => by cases hx
  try dsimp only
  split
  · rename_i u through eq
    try dsimp only
    refine returnsIf (returnsAfter fun _ => ?_) ?_
    all_goals
      refine returnsLoop (P := fun ls => ∀ x ∈ ls, MatchBinder cx e out x) nothing ?_
      intro a _ prior ok
      try dsimp only
      cases a.head with
      | variant name binds site =>
        try dsimp only
        generalize enumOf cx.inv u = enumDecl
        split
        · split
          · exact returnsAfter fun _ => returnsPure ok
          · rename_i vname _
            refine returnsAfter fun _ => returnsYield (returnsLoop ok ?_)
            rintro ⟨fld, y⟩ _ acc valid
            try dsimp only
            split
            · rename_i ft ro owner get
              refine returnsPure fun x hx => ?_
              rcases List.mem_append.mp hx with hx | hx
              · exact valid x hx
              · rw [List.mem_singleton.mp hx]
                exact ⟨u, through, vname, fld, _, eq, get, rfl⟩
            · exact returnsAfter fun _ => returnsPure valid
        · exact returnsPure ok
      | _ =>
        repeat' first
          | with_reducible refine returnsAfter (fun _ => ?_)
          | with_reducible refine returnsPure ?_
          | exact ok
          | dsimp only
          | split
  · exact returnsAfter fun _ => returnsPure nothing

end ViewsProof
end Kernel
