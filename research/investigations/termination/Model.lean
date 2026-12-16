import Std

namespace TerminationResearch

inductive Wait where
  | host | atomic | join
  deriving DecidableEq

inductive Cmd (F S : Type) where
  | done
  | update (change : S → S)
  | seq (first thenDo : Cmd F S)
  | branch (test : S → Bool) (yes no : Cmd F S)
  | loop (test : S → Bool) (body : Cmd F S)
  | call (callee : F) (actual : S → S)
  | await (reason : Wait)
  | atomic (guard : Cmd F S) (ready : S → Bool) (body : Cmd F S)

abbrev Config (F S : Type) := Cmd F S × S
abbrev Outcomes (S : Type) := Wait → S → Option S

def spin {F S : Type} : Cmd F S := .loop (fun _ => true) .done

/-- A step reads no ranking evidence. An atomic grant represents successful
acquisition. Guard attempts before the grant are separate finite regions. -/
def step (body : F → Cmd F S) (resume : Outcomes S) :
    Cmd F S → S → Option (Config F S)
  | .done, _ => none
  | .update change, s => some (.done, change s)
  | .seq .done b, s => some (b, s)
  | .seq a b, s => (step body resume a s).map fun (a', s') => (.seq a' b, s')
  | .branch test yes no, s => some ((if test s then yes else no), s)
  | .loop test b, s =>
      some ((if test s then .seq b (.loop test b) else .done), s)
  | .call f actual, s => some (body f, actual s)
  | .await reason, s => (resume reason s).map fun s' => (.done, s')
  | .atomic guard ready block, s =>
      some (.seq (.await .atomic) (.seq guard (.branch ready block spin)), s)

def advance (body : F → Cmd F S) (resume : Outcomes S)
    (config : Config F S) : Option (Config F S) :=
  step body resume config.1 config.2

inductive Steps (next : C → Option C) : C → C → Prop where
  | refl (start : C) : Steps next start start
  | more : next start = some middle → Steps next middle finish → Steps next start finish

theorem Steps.trans (left : Steps next a b) (right : Steps next b c) :
    Steps next a c := by
  induction left with
  | refl => exact right
  | more h _ ih => exact .more h (ih right)

theorem Steps.excludesInfinite (path : Steps next a b) (halt : next b = none) :
    ¬ ∃ trace : Nat → C, trace 0 = a ∧ ∀ i, next (trace i) = some (trace (i + 1)) := by
  induction path with
  | refl =>
      rintro ⟨trace, start, moves⟩
      have first := moves 0
      rw [start, halt] at first
      contradiction
  | more move _ ih =>
      rintro ⟨trace, start, moves⟩
      apply ih halt
      refine ⟨fun i => trace (i + 1), ?_, fun i => moves (i + 1)⟩
      have first := moves 0
      rw [start, move] at first
      exact (Option.some.inj first).symm

def Finishes (body : F → Cmd F S) (resume : Outcomes S) (c : Cmd F S) (a b : S) : Prop :=
  Steps (advance body resume) (c, a) (.done, b)

theorem finishesSeq (first : Finishes body resume a s t)
    (second : Finishes body resume b t u) :
    Finishes body resume (.seq a b) s u := by
  have lift (start finish : Config F S)
      (h : Steps (advance body resume) start finish) :
      Steps (advance body resume) (.seq start.1 b, start.2) (.seq finish.1 b, finish.2) := by
    induction h with
    | refl => exact .refl _
    | @more start mid endPoint move _ ih =>
        apply Steps.more _ ih
        obtain ⟨command, store⟩ := start
        obtain ⟨newCommand, newStore⟩ := mid
        cases command <;> simp_all [advance, step]
  exact (lift _ _ first).trans (.more rfl second)

structure Book (F S R : Type) where
  body : F → Cmd F S
  rank : F → S → R
  waits : F → Bool
  marked : F → Bool
  pre : F → S → Prop
  post : F → S → S → Prop

/-- Obligations for a finite region. Heap and host primitives appear as
total updates or explicit waits. This judgment does not define execution. -/
inductive Checked (book : Book F S R) (lt : R → R → Prop) (resume : Outcomes S)
    (entry : R) : Bool → Cmd F S → (S → Prop) → (S → Prop) → Prop where
  | done : (∀ s, P s → Q s) → Checked book lt resume entry w .done P Q
  | update : (∀ s, P s → Q (change s)) →
      Checked book lt resume entry w (.update change) P Q
  | seq : Checked book lt resume entry w a P M → Checked book lt resume entry w b M Q →
      Checked book lt resume entry w (.seq a b) P Q
  | branch : Checked book lt resume entry w yes (fun s => P s ∧ test s = true) Q →
      Checked book lt resume entry w no (fun s => P s ∧ test s = false) Q →
      Checked book lt resume entry w (.branch test yes no) P Q
  | loop (rank : S → R) :
      (∀ before, Checked book lt resume entry w b
        (fun s => P s ∧ test s = true ∧ rank s = before)
        (fun s => P s ∧ lt (rank s) before)) →
      (∀ s, P s → test s = false → Q s) →
      Checked book lt resume entry w (.loop test b) P Q
  | call : book.marked f = false → (book.waits f = true → w = true) →
      (∀ s, P s → book.pre f (actual s) ∧ lt (book.rank f (actual s)) entry) →
      (∀ s t, P s → book.post f (actual s) t → Q t) →
      Checked book lt resume entry w (.call f actual) P Q
  | await : (∀ s, P s → ∃ t, resume reason s = some t ∧ Q t) →
      Checked book lt resume entry true (.await reason) P Q
  | atomic : (∀ s, P s → ∃ t, resume .atomic s = some t ∧ G t) →
      Checked book lt resume entry false guard G M →
      (∀ s, M s → ready s = true) →
      Checked book lt resume entry false block M Q →
      Checked book lt resume entry true (.atomic guard ready block) P Q

def Callees (book : Book F S R) (lt : R → R → Prop) (resume : Outcomes S) (entry : R) :=
  ∀ f s, book.marked f = false → book.pre f s → lt (book.rank f s) entry →
    ∃ t, Finishes book.body resume (book.body f) s t ∧ book.post f s t

theorem finiteRegion (wf : WellFounded lt)
    (checked : Checked book lt resume entry w c P Q) (callees : Callees book lt resume entry) :
    ∀ s, P s → ∃ t, Finishes book.body resume c s t ∧ Q t := by
  induction checked with
  | done keep =>
      exact fun s hs => ⟨s, .refl _, keep s hs⟩
  | update keep =>
      exact fun s hs => ⟨_, .more rfl (.refl _), keep s hs⟩
  | seq _ _ first second =>
      intro s hs
      obtain ⟨t, ht, hm⟩ := first s hs
      obtain ⟨u, hu, hq⟩ := second t hm
      exact ⟨u, finishesSeq ht hu, hq⟩
  | @branch yes test no P Q _ _ _ onTrue onFalse =>
      intro s hs
      cases decision : test s
      · obtain ⟨t, ht, hq⟩ := onFalse s ⟨hs, decision⟩
        exact ⟨t, .more (by simp [advance, step, decision]) ht, hq⟩
      · obtain ⟨t, ht, hq⟩ := onTrue s ⟨hs, decision⟩
        exact ⟨t, .more (by simp [advance, step, decision]) ht, hq⟩
  | @loop b test P Q w rank _ exit bodyRuns =>
      have runFrom (r : R) : ∀ s, P s → rank s = r →
          ∃ t, Finishes book.body resume (.loop test b) s t ∧ Q t := by
        induction r using wf.induction with
        | h r ih =>
            intro s hs heq
            cases decision : test s
            · exact ⟨s, .more (by simp [advance, step, decision]) (.refl _), exit s hs decision⟩
            · obtain ⟨mid, bodyPath, inv, decreases⟩ := bodyRuns r s ⟨hs, decision, heq⟩
              obtain ⟨t, loopPath, hq⟩ := ih (rank mid) decreases mid inv rfl
              exact ⟨t, .more (by simp [advance, step, decision]) (finishesSeq bodyPath loopPath), hq⟩
      exact fun s hs => runFrom (rank s) s hs rfl
  | call unmarked _ transfer keep =>
      intro s hs
      obtain ⟨hpre, hlt⟩ := transfer s hs
      obtain ⟨t, path, post⟩ := callees _ _ unmarked hpre hlt
      exact ⟨t, .more rfl path, keep s t hs post⟩
  | await resolve =>
      intro s hs
      obtain ⟨t, ht, hq⟩ := resolve s hs
      exact ⟨t, .more (by simp [advance, step, ht]) (.refl _), hq⟩
  | @atomic P G guard M ready block Q granted _ readyTrue _ guardRuns blockRuns =>
      intro s hs
      obtain ⟨t, ht, hg⟩ := granted s hs
      obtain ⟨mid, guardPath, hm⟩ := guardRuns t hg
      obtain ⟨u, blockPath, hq⟩ := blockRuns mid hm
      have chose : Finishes book.body resume (.branch ready block spin) mid u :=
        .more (by simp [advance, step, readyTrue mid hm]) blockPath
      have acquired : Finishes book.body resume (.await .atomic) s t :=
        .more (by simp [advance, step, ht]) (.refl _)
      exact ⟨u, .more rfl (finishesSeq acquired (finishesSeq guardPath chose)), hq⟩

def CheckedBook (book : Book F S R) (lt : R → R → Prop) (resume : Outcomes S) :=
  ∀ f s, book.marked f = false → book.pre f s →
    Checked book lt resume (book.rank f s) (book.waits f) (book.body f) (· = s) (book.post f s)

theorem unmarkedReturns (wf : WellFounded lt) (all : CheckedBook book lt resume)
    (unmarked : book.marked f = false) (pre : book.pre f s) :
    ∃ t, Finishes book.body resume (book.body f) s t ∧ book.post f s t := by
  have calls (r : R) : ∀ f s, book.rank f s = r → book.marked f = false → book.pre f s →
      ∃ t, Finishes book.body resume (book.body f) s t ∧ book.post f s t := by
    induction r using wf.induction with
    | h r ih =>
        intro f s hr hm hp
        refine finiteRegion wf (all f s hm hp) ?_ s rfl
        intro g a hg hpre hlt
        exact ih (book.rank g a) (hr ▸ hlt) g a rfl hg hpre
  exact calls (book.rank f s) f s rfl unmarked pre

theorem A (wf : WellFounded lt) (all : CheckedBook book lt resume)
    (unmarked : book.marked f = false) (pre : book.pre f s) :
    (∃ t, Finishes book.body resume (.call f (fun x => x)) s t ∧ book.post f s t) ∧
    ¬ ∃ trace : Nat → Config F S, trace 0 = (.call f (fun x => x), s) ∧
      ∀ i, advance book.body resume (trace i) = some (trace (i + 1)) := by
  obtain ⟨t, path, post⟩ := unmarkedReturns wf all unmarked pre
  have call : Finishes book.body resume (.call f (fun x => x)) s t := .more rfl path
  exact ⟨⟨t, call, post⟩, call.excludesInfinite rfl⟩

theorem B (wf : WellFounded lt) (all : CheckedBook book lt resume)
    (region : Checked book lt resume entry false c P Q) (pre : P s) :
    (∃ t, Finishes book.body resume c s t ∧ Q t) ∧
    ¬ ∃ trace : Nat → Config F S, trace 0 = (c, s) ∧
      ∀ i, advance book.body resume (trace i) = some (trace (i + 1)) := by
  have callees : Callees book lt resume entry := by
    intro f a hm hp _
    exact unmarkedReturns wf all hm hp
  obtain ⟨t, path, post⟩ := finiteRegion wf region callees s pre
  exact ⟨⟨t, path, post⟩, path.excludesInfinite rfl⟩

end TerminationResearch
