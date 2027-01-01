module

public import Whitefoot.SafetyProof.LaunchParameters
public import Whitefoot.SafetyProof.LaunchActions
public import Whitefoot.OwnProofs.Joins

/-! # The selection behind a saved launch argument [REF-2, OP-10] -/

@[expose] public section


namespace Kernel.MemberEntry

/-- Read the holder at the actual home and through the redirects in
force at preparation. The entire value, including a possibly empty
selection and its keys, is retained. -/
theorem prepared {r : StrandReach} {s t : Store} {before after : List RowEvent}
    {home : String → ActId} {names : List String} {seen : List (String × Held)}
    {next : List (String × Held) → SourcePt} {dest : SourcePt}
    (ran : execRow r (readRefs home names seen fun refs => .finish (.goto (next refs))) s before =
      .ok t after (.goto dest)) :
    ∃ more, dest = next (seen ++ more) ∧ more.map Prod.fst = names ∧
      ∀ x v, (x,v) ∈ more →
        s.get? ((Place.binding (home x) x).redirectBy r.redirect) = some v := by
  induction names generalizing seen before with
  | nil =>
    simp only [readRefs, execRow] at ran
    cases ran
    exact ⟨[], by simp, rfl, by simp⟩
  | cons n names ih =>
    simp only [readRefs, execRow] at ran
    split at ran
    · rename_i h _ got
      obtain ⟨more, out, eq, reads⟩ := ih (seen := seen ++ [(n,h)]) ran
      refine ⟨(n,h) :: more, by simpa using out, by simp [eq], ?_⟩
      intro x v mem
      rcases List.mem_cons.mp mem with same | rest
      · cases same
        exact got
      exact reads _ _ rest
    · cases ran

variable {Ty : Type} [DecidableEq Ty]

theorem postBounds {c : Ctx Ty} {a : AState Ty} {x : RPlace Ty} {w : Ty}
    {xl t : Loc Ty} {h : Holder Ty} {change : WindowChange}
    (ok : h.invalid = none) (mem : h ∈ (endWindowRefs c a x w (callKeeps c a change)).holders)
    (window : xl ∈ resolve a x) (target : t ∈ h.targets) (inside : intoWindow c w xl t = true) :
    windowBounds a xl t ≠ [] ∧ ∀ q ∈ windowBounds a xl t, c.after q = true := by
  have keep := (windowSurvival c a x w _ h ok mem).2 xl window t target inside
  simp [callKeeps] at keep
  exact ⟨keep.1.2, keep.2⟩

/-- The physical part of a single action. For an action of the holder's
strand the correspondence maps a destructive event back to a failed
ownership test. An intervening strand must rule out that event by its
own access evidence. Scope and atomic completion are checked separately. -/
def PhysicalMatches (c : Ctx Ty) (h : Holder Ty) (tests : List (InvEv (Loc Ty) String))
    (root : Root) (ts : List Place) (support : RefSupport) (e : Event) : Prop :=
  (∀ q ps b, e.kind = .refBind q ps b → q ≠ root) ∧
  completesState root ts support e = false ∧
  ∀ ev, invEvOf (fun _ => none) e (some (root, ts, support)) = some ev →
    (match ev with | .scopeEnd rs => rs.contains root | _ => false) = false ∧
    (ts.any (invalidates machineRel ev) = true ∨ support.endedBy ev = true →
      ∃ test ∈ tests, (∃ l ∈ h.targets, invalidates (staticRel c) test l = true) ∨
        ∃ k ∈ h.dependencies, invalidates (RowEditAccess.keyRel c) test k.selector = true)

structure Selected (root : Root) (ts : List Place) (support : RefSupport)
    (i : Nat) (t : History) : Prop where
  recorded : lastBind t root = some (i, ts, support)
  valid : refValid t root = true

/-- Check a proposed justification at the current access. The root and
index come from the original binding, independently of the proposed record.
The history must include the events up to this access. -/
def useAt (t : History) (root : Root) (i : Nat) (v : Held) (candidate : Root) (index : Nat) : Bool :=
  match v.targets with
  | none => false
  | some ts => decide (candidate = root ∧ index = i ∧ lastBind t root = some (i, ts, v.support)) &&
      refValid t root

theorem useAt_iff {t : History} {root candidate : Root} {i index : Nat} {v : Held} {ts : List Place}
    (targets : v.targets = some ts) :
    useAt t root i v candidate index = true ↔
      candidate = root ∧ index = i ∧ Selected root ts v.support i t := by
  simp only [useAt, targets, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨r, n, bind⟩, ok⟩ => ⟨r, n, bind, ok⟩,
    fun ⟨r, n, sel⟩ => ⟨⟨r, n, sel.recorded⟩, sel.valid⟩⟩

def throughWrite (prior : History) (s o : StrandId) (src dst : Root) : History :=
  Creation.appendEvents prior s o
    [.access {kind := .read, place := ⟨src, []⟩}, .access {kind := .write, place := ⟨dst, []⟩}]

def sentHistory (prior : History) (s o : StrandId) (src dst : Root) (v : Held) : History :=
  let write : Access := {kind := .write, place := ⟨dst, []⟩}
  Creation.appendEvents prior s o
    (.access {kind := .read, place := ⟨src, []⟩} ::
      (RowEvent.ofWrite write write.place v).map RowEvent.toEvKind)

/-- A transfer changes the holder of the live selection. Check the old
record through the write, and require the very next event to supply the
outer record used at the later read. -/
def handBackUse (prior current : History) (s o : StrandId) (src dst : Root)
    (i : Nat) (v : Held) (candidate : Root) (index : Nat) : Bool :=
  let through := throughWrite prior s o src dst
  let sent := sentHistory prior s o src dst v
  decide (current.extract 0 sent.size = sent) &&
    useAt prior src i v src i && useAt through src i v src i &&
    useAt current dst through.size v candidate index

#print axioms useAt_iff

theorem formed (t : History) (e : Event) {root : Root} {ts : List Place} {support : RefSupport}
    (bind : e.kind = .refBind root ts support) :
    Selected root ts support t.size (t.push e) := by
  have last : lastBind (t.push e) root = some (t.size, ts, support) := by
    simp [Creation.last_push, bind]
  refine ⟨last, ?_⟩
  simp only [refValid, refValidWith, last, Array.size_push, List.all_eq_true]
  intro k mem
  obtain ⟨below, above⟩ := List.mem_filter.mp mem
  have lt := List.mem_range.mp below
  have gt := of_decide_eq_true above
  omega

variable {R : Reader} {w : Witness R} {src : SourceProgram} {code : Started SiteCode}
  {env : Env} {ms : Nat → Machine SourcePt} {j : Nat}

/-- Every matching window change of this event must occur inside the
very same edit list. No choice of the ordinary invalidation tests can
discharge this requirement. -/
structure ActionMatches (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j idx : Nat) (e : Event)
    (c : Ctx R.BodyTy) (a b : AState R.BodyTy) (h : Holder R.BodyTy)
    (tests : List (InvEv (Loc R.BodyTy) String)) (root : Root) (ts : List Place)
    (support : RefSupport) : Prop where
  physical : PhysicalMatches c h tests root ts support e
  windows : ∀ ctx mid x ty change xl val s act,
    WindowAt w src code env ms j ts support idx e ctx mid x ty change xl val s act →
    c = ctx ∧ ∃ front back, tests = front ++ back ∧ RowEditEvents.Steps ctx a mid front ∧
      WindowTransfer ctx mid b back h x ty change xl ∧
      ∃ l ∈ h.targets, locHolds ctx.tc val s act l ts support.base = true ∧
        overlapsLoc ctx.tc ctx.proves l (xl.extend [.part ty .filled]) = true ∧
        mayProperPrefixAt ctx xl l = true

theorem Selected.advance {root : Root} {ts : List Place} {support : RefSupport} {i : Nat}
    {t : History} {e : Event} {c : Ctx R.BodyTy} {a b : AState R.BodyTy} {tests} {h : Holder R.BodyTy}
    (prev : Selected root ts support i t) (steps : RowEditEvents.Steps c a b tests)
    (ok : h.invalid = none) (mem : h ∈ b.holders)
    (action : ActionMatches w src code env ms j t.size e c a b h tests root ts support) :
    h ∈ a.holders ∧ Selected root ts support i (t.push e) := by
  obtain ⟨prior, spared⟩ := steps.survive ok mem
  obtain ⟨apart, calm, interpret⟩ := action.physical
  have same : lastBind (t.push e) root = lastBind t root := by
    rw [Creation.last_push]
    split
    · rename_i q ps base kind
      simp [apart q ps base kind]
    · rfl
  refine ⟨prior, same.trans prev.recorded, Creation.valid_push prev.recorded prev.valid e same ?_ calm⟩
  intro ev kind
  obtain ⟨scope, matchTest⟩ := interpret ev kind
  have no : ¬ (ts.any (invalidates machineRel ev) = true ∨ support.endedBy ev = true) := by
    intro hit
    obtain ⟨test, testMem, fail⟩ := matchTest hit
    rcases fail with ⟨l, hl, bad⟩ | ⟨k, hk, bad⟩
    · rw [spared test testMem l hl] at bad
      contradiction
    · rw [steps.survive_keys ok mem test testMem k.selector (Holder.selector_supports hk)] at bad
      contradiction
  exact ⟨Bool.eq_false_iff.mpr (fun hit => no (.inl hit)),
    Bool.eq_false_iff.mpr (fun hit => no (.inr hit)), scope⟩

/-- One original binding, up to the use. Rebinding starts a new trail.
A copied value does not replace the root or restart its history. -/
inductive Trail (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (root : Root) (ts : List Place)
    (v : Held) (i bound : Nat) : Holder R.BodyTy → History → AState R.BodyTy → Prop where
  | start {h : Holder R.BodyTy} {t : History} {e : Event} {a : AState R.BodyTy}
      (source : BindingSource w src code env ms bound root v ts i h a)
      (atIndex : i = t.size) (bind : e.kind = .refBind root ts v.support) :
      Trail w src code env ms j root ts v i bound h (t.push e) a
  | step {h : Holder R.BodyTy} {t : History} {e : Event} {a b : AState R.BodyTy}
      {c : Ctx R.BodyTy} {tests}
      (prev : Trail w src code env ms j root ts v i bound h t a) (steps : RowEditEvents.Steps c a b tests)
      (action : ActionMatches w src code env ms j t.size e c a b h tests root ts v.support) :
      Trail w src code env ms j root ts v i bound h (t.push e) b
  | incoming {h : Holder R.BodyTy} {t : History} {a b : AState R.BodyTy} {node : Nat}
      (edge : Joins.Carries node a.holders b.holders)
      (previous : ∀ old ∈ a.holders, old.name = h.name → Joins.Retains node old h →
        Trail w src code env ms j root ts v i bound old t a) :
      Trail w src code env ms j root ts v i bound h t b

theorem Trail.selection {h : Holder R.BodyTy} {root : Root} {ts : List Place} {v : Held}
    {i bound : Nat} {t : History} {a : AState R.BodyTy}
    (path : Trail w src code env ms j root ts v i bound h t a)
    (ok : h.invalid = none) (mem : h ∈ a.holders) :
    Selected root ts v.support i t ∧
      ∃ first state, BindingSource w src code env ms bound root v ts i first state := by
  induction path with
  | start source atIndex bind =>
    refine ⟨?_, _, _, source⟩
    rw [atIndex]
    exact formed _ _ bind
  | step _ steps action ih =>
    obtain ⟨selected, origin⟩ := ih ok (steps.survive ok mem).1
    exact ⟨(selected.advance steps ok mem action).2, origin⟩
  | incoming edge _ ih =>
    obtain ⟨old, atEdge, name, valid, retains⟩ := edge _ mem ok
    exact ih old atEdge name retains valid atEdge

/-- The part of an existing selection's history between two cuts.
Each event is checked against the edits for this holder at its own index. -/
inductive Segment (w : Witness R) (src : SourceProgram) (code : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (j : Nat) (root : Root)
    (ts : List Place) (support : RefSupport) (start : History) :
    History → Prop where
  | here : Segment w src code env ms j root ts support start start
  | more {t : History} {e : Event} {c : Ctx R.BodyTy} {a b : AState R.BodyTy}
      {tests} {h : Holder R.BodyTy}
      (prev : Segment w src code env ms j root ts support start t)
      (steps : RowEditEvents.Steps c a b tests)
      (ok : h.invalid = none) (mem : h ∈ b.holders)
      (action : ActionMatches w src code env ms j t.size e c a b h tests root ts support) :
      Segment w src code env ms j root ts support start (t.push e)

theorem Segment.keep {start stop : History} {root : Root} {ts : List Place}
    {support : RefSupport} {i : Nat}
    (seg : Segment w src code env ms j root ts support start stop)
    (initial : Selected root ts support i start) : Selected root ts support i stop := by
  induction seg with
  | here => exact initial
  | more _ steps ok mem action ih => exact (ih.advance steps ok mem action).2

private theorem sentRecord {prior : History} {s o : StrandId} {srcRoot dst : Root}
    {ts : List Place} {v : Held} (targets : v.targets = some ts) :
    Selected dst ts v.support (throughWrite prior s o srcRoot dst).size
      (sentHistory prior s o srcRoot dst v) := by
  have eq : sentHistory prior s o srcRoot dst v =
      (throughWrite prior s o srcRoot dst).push ⟨s, .refBind dst ts v.support, o, false⟩ := by
    simp [sentHistory, throughWrite, RowEvent.ofWrite, targets, RowEvent.toEvKind,
      Creation.append_cons]
  rw [eq]
  exact formed _ _ rfl

/-- Keep the formation witness from the inner segment. A later scope end
may invalidate the inner holder without touching the outer selection. -/
theorem Trail.handBack {h : Holder R.BodyTy} {srcRoot dst : Root} {ts : List Place}
    {v : Held} {i bound : Nat} {prior current : History} {a : AState R.BodyTy}
    {s o : StrandId}
    (path : Trail w src code env ms j srcRoot ts v i bound h prior a)
    (ok : h.invalid = none) (mem : h ∈ a.holders)
    (targets : v.targets = some ts)
    (transfer : Segment w src code env ms j srcRoot ts v.support prior
      (throughWrite prior s o srcRoot dst))
    (sent : let t := sentHistory prior s o srcRoot dst v
            current.extract 0 t.size = t)
    (later : Segment w src code env ms j dst ts v.support
      (sentHistory prior s o srcRoot dst v) current) :
    (∃ first state, BindingSource w src code env ms bound srcRoot v ts i first state) ∧
    (∀ candidate index, handBackUse prior current s o srcRoot dst i v candidate index = true ↔
      candidate = dst ∧ index = (throughWrite prior s o srcRoot dst).size) := by
  obtain ⟨inner, origin⟩ := path.selection ok mem
  have kept := transfer.keep inner
  have outer := later.keep (sentRecord targets)
  refine ⟨origin, fun candidate index => ?_⟩
  simp only [handBackUse, Bool.and_eq_true, decide_eq_true_eq, useAt_iff targets]
  exact ⟨fun test => ⟨test.2.1, test.2.2.1⟩, fun same =>
    ⟨⟨⟨sent, trivial, trivial, inner⟩, trivial, trivial, kept⟩, same.1, same.2, outer⟩⟩

#print axioms Trail.handBack

#print axioms prepared
#print axioms postBounds
#print axioms formed
#print axioms Selected.advance
#print axioms Trail.selection

end Kernel.MemberEntry
