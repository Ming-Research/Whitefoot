module

public import Whitefoot.SiteProgress
public import Whitefoot.PrefixExecution
public import Whitefoot.GuardProgress

/-! # Type progress for ordinary rows, atomic guards and dispatch operands -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {input : Input T}

def Ordinary (tc : TypeCells T) (input : Input T) (s : WalkState T) (row : Row SourcePt) :=
  Ready tc input finished s (fun _ => row)

private theorem copiesFinish (home : String → ActId) (names : List String) (read : List (String × Held))
    (ctl : List (String × Held) → Control SourcePt) (xs : List Held) :
    Follows finished xs (fun _ => readRefs home names read fun vs => .finish (ctl vs)) := by
  induction names generalizing read xs with
  | nil => exact .done ⟨_, rfl⟩
  | cons n names ih =>
    rw [readRefs]
    exact .read fun v rest _ => ih (read ++ [(n, v)]) rest

theorem ends : Ends tc (Ordinary tc input) where
  toRules := rules
  finish _ _ _ _ _ := .done ⟨_,rfl⟩
  copies _ home names read ctl xs _ _ := copiesFinish home names read ctl xs

def Guarded (tc : TypeCells T) (input : Input T) (s : WalkState T) (test : Test) :=
  ∀ xs prior, Cursor tc input s xs prior → TestFollows xs test

theorem testRules : Rules tc (Tests (Guarded tc input)) := by
  have eq : Tests (Guarded tc input) = Ready tc input testEnd := by
    funext s ev
    exact propext ⟨fun h _ _ cur => .done (h _ _ cur),fun h _ _ cur => (h _ _ cur).test⟩
  rw [eq]
  exact rules

variable [DecidableEq T] {c : SiteCode} {pt : SourcePt} {tape : Tape T} {act : ActId}

theorem code (sound : x.Sound tc c.base.params c.base.source)
    (law : RowTypeTables x tc c.base.params c.base.source)
    (ok : (codeWalk x tc c pt act).sound tape = true)
    (last : Journal.sites T = Walk.sites (codeWalk x tc c pt act) tape) :
    Ordinary tc input {rest := tape} (c.rowAt pt act) ∨ ∃ w : MemberAt, c.rowAt pt act = w.handBack act := by
  have h := checked ok last
  have final : Bounded (T := T) (fun _ : Unit => Listed) := fun _ _ h => h
  simp only [codeWalk, codePlan] at h
  unfold SiteCode.rowAt
  split <;> simp only [*] at h
  · exact .inl (site ends h)
  split <;> simp only [*] at h
  · exact .inl (plain final ends sound law h)
  · split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at h
    · split
      · exact .inl (ends.finish _ _)
      simp only [*,Bool.false_eq_true,↓reduceIte] at h
      split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at h
      · exact .inl (memberCall final ends sound law h)
      · exact .inl (source final ends sound law h)
    · exact .inl (source final ends sound law h)
  · rename_i w _
    split <;> simp only [*,Bool.false_eq_true,↓reduceIte] at h
    · split
      · exact .inr ⟨w,rfl⟩
      simp only [*,Bool.false_eq_true,↓reduceIte] at h
      have ms : x.Sound tc c.marking.base.params c.marking.base.source :=
        ⟨sound.word,sound.truth,sound.operation,sound.outcome⟩
      have ml : RowTypeTables x tc c.marking.base.params c.marking.base.source :=
        ⟨law.primitive,law.keys,fun ck tag fs t ts e => law.construction ck tag fs t ts e⟩
      exact .inl (fun _ _ cur => (plain final ends ms ml h _ _ cur).member w act)
    · exact .inl (source final ends sound law h)
  · exact .inl (source final ends sound law h)




abbrev Dispatch := (Option Place × Held → Row SourcePt) → Row SourcePt

def hands (tc : TypeCells T) (κ : Kind T) (_ : List Held) (ev : Dispatch) :=
  ∃ a : Option Place × Held, κ.admits tc a.2 ∧ ev = fun k => k a

theorem dispatchReady (sound : x.Sound tc c.base.params c.base.source)
    (law : RowTypeTables x tc c.base.params c.base.source) (κ : Kind T)
    (ok : match Walk.run (operandWalk x tc c pt) tape with
      | .ok (κ', _) => κ' = κ
      | .error e => e = .stops)
    (last : Journal.sites T = Walk.sites (operandWalk x tc c pt) tape) :
    Ready tc input (hands tc κ) {rest := tape} (sourceOperand c pt act) := by
  have h : Check (operandWalk x tc c pt) {rest := tape} (fun k t => k = κ ∧ Listed t) := by
    unfold Walk.run at ok
    unfold Check
    cases e : (ExceptT.run (operandWalk x tc c pt)).run {rest := tape} with
    | mk res st =>
      unfold Walk.sites at last
      rw [e] at ok last
      have l : Listed st := by unfold Listed; rw [last]; exact List.prefix_refl _
      cases res <;> exact ⟨ok,l⟩
  exact operand (act := act) (rules (input := input) (K := hands tc κ)) sound law
    (fun _ _ g => g.2) h (fun v k => k v) fun a _ g b fit _ _ _ =>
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
    · have f := ready _ _ (startCursor exp (acceptsRow ans))
      rcases f.exec () reach store acc rfl with ⟨_,_,⟨ctl,d⟩,_,_,eq⟩ | ⟨_,ne,eq⟩
      · rw [eq (),d,execRow] at stopped
        cases stopped
      · cases (eq ()).symm.trans stopped
        exact ne
    · rw [e] at stopped
      have h := w.handBack_ends act (K := fun _ => True) (out := fun _ => False) trivial
      rcases h.stuck stopped with bad | own
      · contradiction
      · rw [own]; decide
  · intro ok o h n seen may store flat widths exp ans acc why stopped
    letI : Journal T := ⟨Walk.sites (headerWalk x tc c pt) tape⟩
    let input : Input T := ⟨pt,act,_,widths,exp.reached⟩
    have ready := RowProgress.guard sound law ok rfl (testRules (input := input))
      (fun _ _ _ _ _ => .result) seen (fun w a _ g _ _ cur => (g _ _ cur).member w a) may
    have f := ready _ _ (startCursor exp (acceptsTest ans))
    exact f.stuck _ _ _ _ rfl stopped
  · intro κ ok ev k₀ reach store flat widths exp ans acc
    letI : Journal T := ⟨Walk.sites (operandWalk x tc c pt) tape⟩
    let input : Input T := ⟨pt,act,_,widths,exp.reached⟩
    have f := dispatchReady (input := input) (act := act) sound law κ ok rfl _ _ (startCursor exp (acceptsRow ans))
    rcases f.exec k₀ reach store acc rfl with ⟨_,_,⟨a,fit,rfl⟩,m,events,eq⟩ | ⟨w,_,eq⟩
    · exact .inl ⟨a,fit,m,events,eq⟩
    · exact .inr ⟨w,eq⟩

end Kernel
