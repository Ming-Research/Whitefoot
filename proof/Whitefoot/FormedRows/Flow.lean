module

public import Whitefoot.FormedRows
public import Whitefoot.FormedRows.Calls

/-! # Entries and continuations of an ordinary row

The entry of a callee stays an entry when the call is in a member. Only
the continuation is redirected. Keep the two obligations separate.
-/

@[expose] public section


namespace Kernel.FormedRows

inductive Entry (src : Source) : SourcePt → Prop
  | function {g : SourceFn} : src.fn? g.name = some g → Entry src (entryOf g)
  | supplied {e : SourcePt} : e.fn = suppliedFn → e.caller = none → Entry src e

def Flow (src : Source) (tail : Prop) (next : SourcePt → Prop) : Control SourcePt → Prop
  | .call e _ _ q | .start e _ _ q _ => Entry src e ∧ next q
  | .tail e _ _ => tail ∧ Entry src e
  | .atomicBegin _ h q => (∀ seen, TestEnds Other (h.test seen)) ∧ next q
  | .goto q | .join q | .joinOne _ q | .create _ _ _ _ q | .share _ _ q | .close _ _ q
  | .scopeExit _ _ q | .atomicEnd q | .host _ _ _ _ _ q | .input _ q => next q
  | .ret _ | .endExecution .. => True
  | .overlap .. => False

abbrev Flows (src : Source) (tail : Prop) (next : SourcePt → Prop) := RowEnds (Flow src tail next) Other

variable {fuel : Nat} {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId}
  {scope : List (String × String)} {g : SourceFn} {as : List (String × Tree)}
  {args : List Tree} {t : CallTarget} {tail : Prop} {next : SourcePt → Prop}
  {resume : Option SourcePt} {dest : Place} {dests : List Place}

theorem Flow.finish {ctl : Control SourcePt} (h : Flow src tail next ctl) : Finish tail ctl := by
  cases ctl
  case tail => exact h.1
  case atomicBegin => exact h.1
  all_goals trivial

theorem Flow.reaches {ctl : Control SourcePt} (h : Flow src tail next ctl) {p : SourcePt}
    (mem : p ∈ ctl.reaches) : Entry src p ∨ next p := by
  cases ctl <;> simp [Control.reaches, Control.memberEntries, Control.entries, Control.continuations] at mem
  all_goals simp only [Flow] at h
  all_goals first
    | contradiction
    | (rcases mem with rfl | rfl; exact .inl h.1; exact .inr h.2)
    | (subst p; first | exact .inr h | exact .inr h.2 | exact .inl h.2)

theorem SourceCall.ends (h : SourceCall src fuel g as) (ok : ∀ q, resume = some q → next q) :
    Flows src tail next (callRow (fun q _ => q) prm src act scope fuel g as dests resume) := by
  apply args_ends h.atoms
  intro vs
  cases resume with
  | none => exact .outside _ (by decide +kernel)
  | some q => exact .finish _ ⟨.function h.found, ok q rfl⟩

theorem Supplied.enter (h : Supplied t) {hs : List Held} (ok : ∀ q, resume = some q → next q) :
    Flows src tail next (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  apply passed_ends
  intro vs
  cases resume with
  | none => exact .outside _ (by decide +kernel)
  | some q =>
    have step := ok q rfl
    dsimp only
    split
    · next e kind =>
      obtain ⟨fn, role⟩ := h e kind
      exact .finish _ ⟨.supplied fn role, step⟩
    · repeat' first
        | exact .finish _ step
        | exact .finish _ True.intro
        | exact .outside _ (by decide +kernel)
        | split

theorem Supplied.ends (h : Supplied t) (atoms : Atoms fuel args) (ok : ∀ q, resume = some q → next q) :
    Flows src tail next (targetRow (fun q _ => q) prm src act scope fuel t args dest resume) :=
  atoms.ends fun _ => h.enter ok

theorem Supplied.start (h : Supplied t) (atoms : Atoms fuel args) {slot : Option Place}
    (ok : ∀ q, resume = some q → next q) :
    Flows src tail next (startTargetRow (fun q _ => q) prm src act scope fuel t args slot resume) := by
  unfold startTargetRow
  apply atoms.ends
  intro vs
  apply passed_ends
  intro bound
  split
  · exact .outside _ (by decide +kernel)
  split
  · next e q kind =>
    obtain ⟨fn, role⟩ := h e kind
    exact .finish _ ⟨.supplied fn role, ok q rfl⟩
  all_goals exact .outside _ (by decide +kernel)

theorem tail_ends {info : PosLookup} (found : src.fn? g.name = some g) (allowed : tail)
    (atoms : Atoms fuel args) :
    Flows src tail next (tailRow (fun q _ => q) prm src info pt act scope fuel g args) :=
  atoms.ends fun _ => passed_ends fun _ => .finish _ ⟨allowed, .function found⟩

theorem object_ends {op : ObjectOp} {v : Held} {q : SourcePt} (ok : next q) :
    Flows src tail next (op.apply v dest q) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .finish _ ok
    | exact .outside _ (by decide +kernel)
    | (apply RowEnds.read; intro)
    | split

end Kernel.FormedRows
