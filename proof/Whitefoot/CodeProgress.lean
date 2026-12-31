module

public import Whitefoot.SiteProgress
public import Whitefoot.PrefixExecution

/-! # Type progress for ordinary rows, atomic guards and dispatch operands -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {input : Input T}

def Ordinary (tc : TypeCells T) (input : Input T) (s : WalkState T) (used : List Held) (row : Row SourcePt) :=
  Ready tc input finished s used (fun _ => row)

theorem ends : Ends tc input.actor (Ordinary tc input) where
  toRules := rules
  finishes _ _ _ _ _ _ _ := .done ⟨_,rfl⟩

def Guarded (tc : TypeCells T) (input : Input T) (s : WalkState T) (used : List Held) (test : Test) :=
  ∀ xs prior, Cursor tc input s xs prior → input.values = used ++ xs → TestFollows xs test

theorem testRules : Rules tc input.actor (Tests (Guarded tc input)) := by
  have eq : Tests (Guarded tc input) = Ready tc input testEnd := by
    funext s used ev
    exact propext ⟨fun h _ _ cur all => .done (h _ _ cur all),fun h _ _ cur all => (h _ _ cur all).test⟩
  rw [eq]
  exact rules

variable [DecidableEq T] {c : SiteCode} {pt : SourcePt} {tape : Tape T}

theorem code (sound : x.Sound tc c.base.params c.base.source)
    (law : RowTypeTables x tc c.base.params c.base.source)
    (ok : (codeWalk x tc c pt input.actor).sound tape = true)
    (last : Journal.sites T = Walk.sites (codeWalk x tc c pt input.actor) tape) :
    Ordinary tc input {rest := tape} [] (c.rowAt pt input.actor) ∨ ∃ w : MemberAt, c.rowAt pt input.actor =
      w.handBack input.actor := by
  have h := checked ok last
  have final : Bounded (T := T) (fun _ : Unit => Listed) := fun _ _ h => h
  simp only [codeWalk] at h
  unfold SiteCode.rowAt
  split <;> simp only [*] at h
  · exact .inl (site ends h (Q := Fresh) _ rfl)
  split <;> simp only [*] at h
  · exact .inl (plain final ends sound law h _ rfl)
  · split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at h
    · split
      · exact .inl (ends.finish _ _ (Q := Fresh) _ rfl)
      simp only [*,Bool.false_eq_true,↓reduceIte] at h
      split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at h
      · exact .inl (memberCall final ends sound law h _ rfl)
      · exact .inl (source final ends sound law h _ rfl)
    · exact .inl (source final ends sound law h _ rfl)
  · rename_i w _
    split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at h
    · split
      · exact .inr ⟨w,rfl⟩
      simp only [*,Bool.false_eq_true,↓reduceIte] at h
      have ms : x.Sound tc c.marking.base.params c.marking.base.source :=
        ⟨sound.word,sound.truth,sound.operation,sound.outcome⟩
      have ml : RowTypeTables x tc c.marking.base.params c.marking.base.source :=
        ⟨law.primitive,law.keys,fun ck tag fs t ts e => law.construction ck tag fs t ts e⟩
      exact .inl (fun _ _ cur all => (plain final ends ms ml h _ rfl _ _ cur all).member w input.actor)
    · exact .inl (source final ends sound law h _ rfl)
  · exact .inl (source final ends sound law h _ rfl)

abbrev Dispatch := (Option Place × Held → Row SourcePt) → Row SourcePt

def hands (tc : TypeCells T) (κ : Kind T) (_ : List Held) (ev : Dispatch) :=
  ∃ a : Option Place × Held, κ.admits tc a.2 ∧ ev = fun k => k a

theorem dispatchReady (sound : x.Sound tc c.base.params c.base.source)
    (law : RowTypeTables x tc c.base.params c.base.source) (κ : Kind T)
    (ok : match Walk.run (operandWalk x tc c pt) tape with
      | .ok (κ', _) => κ' = κ
      | .error e => e = .stops)
    (last : Journal.sites T = Walk.sites (operandWalk x tc c pt) tape) :
    Ready tc input (hands tc κ) {rest := tape} [] (sourceOperand c pt input.actor) := by
  have h : Check (operandWalk x tc c pt) {rest := tape} (fun k t => k = κ ∧ Listed t) := by
    unfold Walk.run at ok
    unfold Check
    cases e : (ExceptT.run (operandWalk x tc c pt)).run {rest := tape} with
    | mk res st =>
      unfold Walk.sites at last
      rw [e] at ok last
      have l : Listed st := by unfold Listed; rw [last]; exact List.prefix_refl _
      cases res <;> exact ⟨ok,l⟩
  exact operand (rules (input := input) (K := hands tc κ)) sound law
    (fun _ _ g => g.2) h (fun v k => k v) fun a _ g b fit _ _ _ _ _ =>
      .done ⟨b,g.1 ▸ fit,rfl⟩

end Kernel.RowProgress

namespace Kernel
open RowProgress

theorem typedRowsEnd : TypedRowsEnd := by
  intro T inst x tc c pt act tape sound law
  refine ⟨?_,?_,?_⟩
  · intro ok reach store flat widths exp ans acc why stopped
    letI : Journal T := ⟨Walk.sites (codeWalk x tc c pt act) tape⟩
    let input : Input T := ⟨pt,act,_,widths,exp.reached⟩
    rcases code (input := input) sound law ok rfl with ready | ⟨w,e⟩
    · have f := ready _ _ (startCursor exp (acceptsRow ans)) rfl
      rcases f.exec () reach store acc rfl with ⟨_,_,⟨ctl,d⟩,_,_,eq⟩ | ⟨_,ne,eq⟩
      · have halted := (eq ()).symm.trans stopped
        rw [d,execRow] at halted
        cases halted
      · cases (eq ()).symm.trans stopped
        exact ne
    · have e : c.rowAt pt act = w.handBack act := e
      rw [e] at stopped
      have h := w.handBack_ends act (K := fun _ => True) (out := fun _ => False) trivial
      rcases h.stuck stopped with bad | own
      · contradiction
      · rw [own]; decide
  · intro ok o h n seen may store flat widths exp ans acc why stopped
    letI : Journal T := ⟨Walk.sites (headerWalk x tc c pt) tape⟩
    let input : Input T := ⟨pt,act,_,widths,exp.reached⟩
    have ready := RowProgress.guard sound law ok rfl (testRules (input := input))
      (fun _ _ _ _ _ _ _ => .result) seen (fun w a _ g _ _ cur all => (g _ _ cur all).member w a) may
    have f := ready _ _ (startCursor exp (acceptsTest ans)) rfl
    exact f.stuck _ _ _ _ rfl stopped
  · intro κ ok ev k₀ reach store flat widths exp ans acc
    letI : Journal T := ⟨Walk.sites (operandWalk x tc c pt) tape⟩
    let input : Input T := ⟨pt,act,_,widths,exp.reached⟩
    have f := dispatchReady (input := input) sound law κ ok rfl _ _ (startCursor exp (acceptsRow ans)) rfl
    rcases f.exec k₀ reach store acc rfl with ⟨_,_,⟨a,fit,rfl⟩,m,events,eq⟩ | ⟨w,_,eq⟩
    · exact .inl ⟨a,fit,m,events,eq⟩
    · exact .inr ⟨w,eq⟩

end Kernel
