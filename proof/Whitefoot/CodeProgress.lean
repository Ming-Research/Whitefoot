module

public import Whitefoot.SiteProgress
public import Whitefoot.PrefixExecution
public import Whitefoot.GuardProgress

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

/-- The rows of a code are followed by the same rules as those of its source,
with their keys moved. -/
theorem movedEnds {l : List KeySite} {f : KeySite → KeySite} {act : ActId}
    (map : Journal.sites T = l.map f) (meets : Meets f act input.actor) :
    @Ends T ⟨l⟩ tc act (fun s => Ordinary tc input (s.moved f)) :=
  @Ends.mk T ⟨l⟩ tc act _ (movedRules map meets) (fun _ _ _ _ _ _ _ => .done ⟨_,rfl⟩)

theorem tests (f : KeySite → KeySite) : Tests (fun s => Guarded tc input (s.moved f)) =
    fun s => Ready tc input testEnd (s.moved f) := by
  funext s used ev
  exact propext ⟨fun h _ _ cur all => .done (h _ _ cur all),fun h _ _ cur all => (h _ _ cur all).test⟩

theorem testRules : Rules tc input.actor (Tests (Guarded tc input)) := by
  have eq : Tests (Guarded tc input) = Ready tc input testEnd := by
    funext s used ev
    exact propext ⟨fun h _ _ cur all => .done (h _ _ cur all),fun h _ _ cur all => (h _ _ cur all).test⟩
  rw [eq]
  exact rules

theorem movedTests {l : List KeySite} {f : KeySite → KeySite} {act : ActId}
    (map : Journal.sites T = l.map f) (meets : Meets f act input.actor) :
    @Rules T Bool Unit ⟨l⟩ tc act (Tests fun s => Guarded tc input (s.moved f)) := by
  rw [tests f]
  exact movedRules map meets

/-- The walk of a row whose keys are moved ends as the walk they are moved
from, which lists its own keys. -/
theorem unmoved {w : Walk T Unit} {f : KeySite → KeySite} {tape : Tape T}
    (h : Check (w.moved f) {rest := tape} (fun _ => Listed)) :
    @Check T Unit ⟨Walk.sites w tape⟩ w {rest := tape} (fun _ => @Listed T ⟨Walk.sites w tape⟩) := by
  have run : (ExceptT.run (w.moved f)).run {rest := tape} =
      (((ExceptT.run w).run {rest := tape}).1,((ExceptT.run w).run {rest := tape}).2.moved f) := rfl
  unfold Check at h ⊢
  rw [run] at h
  unfold Walk.sites
  cases e : (ExceptT.run w).run {rest := tape} with
  | mk res t =>
    rw [e] at h
    cases res with
    | ok => exact List.prefix_refl t.sites
    | error => exact ⟨h.1,List.prefix_refl t.sites⟩

variable [DecidableEq T] {c : SiteCode} {pt : SourcePt} {tape : Tape T}

/-- A member's call row, which its caller evaluates. -/
theorem callReady {prm : RowParams} {src : Source} {caller : ActId} (sound : x.Sound tc prm src)
    (law : RowTypeTables x tc prm src)
    (h : Check ((memberWalk x tc prm src pt).moved (.runBy caller)) {rest := tape} (fun _ => Listed))
    (last : Journal.sites T = Walk.sites ((memberWalk x tc prm src pt).moved (.runBy caller)) tape) :
    Ordinary tc input {rest := tape} [] (memberCallRow prm src pt caller) := by
  have ends := movedEnds (tc := tc) (input := input) (l := Walk.sites (memberWalk x tc prm src pt) tape) last .runBy
  have h := unmoved h
  letI : Journal T := ⟨Walk.sites (memberWalk x tc prm src pt) tape⟩
  have row := memberCall (fun _ _ h => h) ends sound law h
  exact row [] rfl

/-- A statement member's row before its names are moved. -/
theorem memberReady {w : MemberAt} (sound : x.Sound tc c.base.params c.base.source)
    (law : RowTypeTables x tc c.base.params c.base.source)
    (h : Check ((plainWalk x tc c pt input.actor).moved (.inMember w)) {rest := tape} (fun _ => Listed))
    (last : Journal.sites T = Walk.sites ((plainWalk x tc c pt input.actor).moved (.inMember w)) tape) :
    Ordinary tc input {rest := tape} [] (c.plainRow pt input.actor) := by
  have ends := movedEnds (tc := tc) (input := input) (l := Walk.sites (plainWalk x tc c pt input.actor) tape) last
    .inMember
  have h := unmoved h
  letI : Journal T := ⟨Walk.sites (plainWalk x tc c pt input.actor) tape⟩
  have row := plain (fun _ _ h => h) ends sound law h
  exact row [] rfl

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
      · exact .inl (callReady sound law h (last.trans (congrArg (Walk.sites · tape)
          (by simp only [codeWalk, *, Bool.false_eq_true,↓reduceIte]))))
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
      exact .inl (fun _ _ cur all => (memberReady ms ml h (last.trans (congrArg (Walk.sites · tape)
        (by simp only [codeWalk, *, Bool.false_eq_true,↓reduceIte]))) _ _ cur all).member w input.actor)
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
    have ready : Guarded tc input {rest := tape} [] (h.test seen) :=
      RowProgress.guard (holds := Guarded tc input {rest := tape} [])
        (fun own => by
          have e : headerWalk x tc c pt = guardWalk x tc c pt := by
            unfold headerWalk
            split
            · exact absurd (by assumption) (own _)
            · rfl
          have walk := RowProgress.checked ok rfl
          rw [e] at walk
          exact RowProgress.header sound law walk (testRules (input := input)) (fun _ _ _ _ _ _ _ => .result) seen)
        (fun w role => by
          have e : headerWalk x tc c pt = (guardWalk x tc c pt).moved (.inMember w) := by
            unfold headerWalk; rw [role]
          have rules := movedTests (tc := tc) (input := input) (l := Walk.sites (guardWalk x tc c pt) tape)
            (congrArg (Walk.sites · tape) e) .inMember
          have walk := RowProgress.checked ok rfl
          rw [e] at walk
          have walk := unmoved walk
          have test : Guarded tc input {rest := tape} []
              ((atomicHeaderAt c.base.params c.base.source {pt with caller := none} act).test seen) := by
            letI : Journal T := ⟨Walk.sites (guardWalk x tc c pt) tape⟩
            have test := RowProgress.header (pt := {pt with caller := none}) sound law walk rules (fun _ _ _ _ _ _ _ => .result) seen
            exact test
          exact fun _ _ cur all => (test _ _ cur all).member w act)
        may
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
