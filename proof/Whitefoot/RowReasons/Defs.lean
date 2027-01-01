module

public import Whitefoot.ReaderTexts
public import Whitefoot.StopStatements

/-!
# Chapter 12's reasons, and what a row of a source's code may give

The stop lists of chapter 12, the reasons a row gives itself (`RowFine`), what
a control goes on to (`Control.Settled`) and how a row's statement stands
(`RowStands`). `RowReasons.lean` says what is proved of them.
-/

@[expose] public section


namespace Kernel

/-! ## Chapter 12's reasons -/

/-- The reasons of chapter 12 that no execution of a source's code gives. The
machine gives the first at a member's waiting host call or end of the
execution; `membersNeverWait` excludes it, from the choice, the waits and the
places. What the code is excludes the others. -/
def codeStops : List String :=
  [whyMemberHost, "a strand with no activation", "a member entry without its site",
   "no statement at a member's position", "a member that moves a part of a binding",
   "a member that the next does not directly follow",
   "a site in no function of the source", "a member with no call of a function of the source",
   "a member that is no expression statement"]

/-- Why a join is stuck at a strand that has a place for its result and left
none. -/
def whyNoResult : String := "a joined context of a binding statement left no result"

/-- Why a join of one binding is stuck where no child of its activation writes
that binding. -/
def whyNoContext : String := "a join of a binding that no context this activation started writes"

/-- The reasons of a start and of its join [WAIT-3]. -/
def joinStops : List String :=
  [whyReturnUnjoined, whyTailUnjoined, whyNoResult, whyNoContext,
   "a join point of no binding statement's starting call",
   "a join in a function that starts no whole statement",
   "a start of a host function"]

/-- Why the row of an atomic statement begins none that names two objects
whose states may change more than once [SHARE-2]. -/
def whyTwoObjects : String := "an atomic statement naming two objects that may change more than once"

/-- The reasons of an atomic statement's beginning, of its row where it names
two objects that may change more than once, and of a self-tail call in its
block [SHARE-2]. That its handle's place holds a handle is a fact of the
place's type, which `stopTable` gives part L3, as it does for a share. -/
def statementStops : List String :=
  ["an atomic statement inside another",
   "an atomic statement on an object every handle of which has ended",
   "an atomic statement on no object",
   whyTwoObjects,
   whyTailInAtomic]

/-- The reasons of an atomic statement's guard [SHARE-2, SHARE-3]. -/
def guardStops : List String :=
  ["a guard's word read of a place that is no live one-word cell's word",
   "a guard's test reads a one-word cell at the point",
   "a guard that writes, consumes or claims",
   "a guard call without a caller",
   "a guard call without a result binding",
   "a guard call without a target",
   "a guard retry before private cleanup"]

/-- The reasons of the reduction at an overlap site's join [WAIT-2]. -/
def reduceStops : List String := ["a member's copy holds no value", "a reduced cell that holds no value"]

/-- Every reason `stopTable` gives chapter 12. -/
def contextTexts : List String := codeStops ++ joinStops ++ statementStops ++ guardStops ++ reduceStops

theorem context_text {why : String} (h : stuckOwner why = some .contexts) : why ∈ contextTexts := by
  unfold stuckOwner at h
  split at h
  · cases h
  · obtain ⟨x, hx, owner⟩ := Option.map_eq_some_iff.mp h
    have table : ∀ x ∈ stopTable, x.1 = .contexts → ∀ r ∈ x.2, ∃ t ∈ contextTexts, r = .exact t := by
      decide +kernel
    have any : (x.2.any (·.matches why)) = true := by
      have found := List.find?_some hx
      exact found
    obtain ⟨r, hr, same⟩ := List.any_eq_true.mp any
    obtain ⟨t, ht, rfl⟩ := table x (List.mem_of_find?_eq_some hx) owner r hr
    have eq : why = t := by simpa [ReasonText.matches] using same
    exact eq ▸ ht

section Stops

variable {C P : Type} [Code C P]

/-- No strand of a race-free execution is stuck for one of the reasons. -/
def NoneStuckFor (c : C) (env : Env) (reasons : List String) : Prop :=
  RaceFreeRuns c env → ∀ (m : Machine P) (s : StrandId) (why : String), Reaches c env (Machine.start c) m →
    stepStrand c env m s = .stop (.stuck why) → why ∉ reasons

/-- Each context a statement starts is joined where the rows say, before its
activation leaves, and has a result for the binding that waits for one; and no
statement starts a host function [WAIT-3]. -/
def JoinsAreDefined (c : C) (env : Env) : Prop := NoneStuckFor c env joinStops

/-- Each atomic statement begins outside every other, on an object with a
handle that has not ended, names at most one object that may change more than
once, and its block holds no self-tail call [SHARE-2]. -/
def StatementsAreDefined (c : C) (env : Env) : Prop := NoneStuckFor c env statementStops

/-- Each guard only reads, and reads one-word cells only before the
statement's point [SHARE-2, SHARE-3]. -/
def GuardsAreDefined (c : C) (env : Env) : Prop := NoneStuckFor c env guardStops

/-- Each join of an overlap site finds a value in each cell it reduces and in
each copy it combines [WAIT-2]. It is owed: that a member's copy holds a value
by #2431, from the statements that write one, and that a reduced cell holds one
by #2118. -/
def ReductionsAreDefined (c : C) (env : Env) : Prop := NoneStuckFor c env reduceStops

end Stops

/-- A reason with an owner that is none of those a source's code excludes. -/
abbrev Fine (why : String) : Prop := stuckOwner why ≠ none ∧ why ∉ codeStops

/-- The reasons of chapter 12 that no row gives where its statement stands as
an accepted source's does (`RowStands`). The machine gives the others of them,
at the row's control, at a join or at a guard. These include failures
of guard call dispatch and cleanup as well as the inline test. -/
def machineStops : List String := statementStops ++ guardStops ++ (joinStops ++ reduceStops)

/-- A reason a row of a source's code gives itself. -/
abbrev RowFine (why : String) : Prop := Fine why ∧ why ∉ machineStops

theorem codeStops_contexts : ∀ why ∈ codeStops, stuckOwner why = some .contexts := by decide +kernel

theorem machineStops_contexts : ∀ why ∈ machineStops, stuckOwner why = some .contexts := by decide +kernel

theorem RowFine.of_other {why : String} (h : stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts) : RowFine why :=
  ⟨⟨h.1, fun mem => h.2 (codeStops_contexts why mem)⟩, fun mem => h.2 (machineStops_contexts why mem)⟩

/-- A reason of a form `stopTable` lists, a name between two texts, has an
owner, which is not chapter 12 where no reason of that chapter has the form. -/
theorem other_of_around {why b a : String} (entry : ∃ x ∈ stopTable, ReasonText.around b a ∈ x.2)
    (apart : ∀ t ∈ contextTexts, (ReasonText.around b a).matches t = false)
    (same : (ReasonText.around b a).matches why = true) :
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts := by
  refine ⟨?_, fun owner => ?_⟩
  · unfold stuckOwner
    split
    · exact Option.some_ne_none _
    · intro none
      obtain ⟨x, hx, hr⟩ := entry
      exact List.find?_eq_none.mp (Option.map_eq_none_iff.mp none) x hx (List.any_eq_true.mpr ⟨_, hr, same⟩)
  · rw [apart why (context_text owner)] at same
    cases same

theorem matches_around (b x a : String) : (ReasonText.around b a).matches (b ++ x ++ a) = true := by
  simp only [ReasonText.matches, String.toList_append, Bool.and_eq_true]
  exact ⟨List.isPrefixOf_iff_prefix.mpr ⟨x.toList ++ a.toList, (List.append_assoc _ _ _).symm⟩,
    List.isSuffixOf_iff_suffix.mpr ⟨_, rfl⟩⟩

/-! ## What a control goes on to -/

variable {P : Type}

/-- Every reason a guard's test gives is one a row may give, or one of a
guard's. -/
def Test.Fine : Test → Prop
  | .read _ k => ∀ h, (k h).Fine
  | .result _ => True
  | .outside why => RowFine why ∨ why ∈ guardStops

/-- An atomic statement's header as a source's rows give it: its guard reads
no one-word cell before the point. -/
def Atomic.Settled (h : Atomic) : Prop := h.words = [] ∧ ∀ vs, (h.test vs).Fine

/-- A control of a source's code: the points it goes on at satisfy `G`, and it is no close and no input, which no row makes. -/
def Control.Settled (G : P → Prop) : Control P → Prop
  | .goto n => G n
  | .call e _ _ r => G e ∧ G r
  | .ret _ => True
  | .tail e _ _ => G e
  | .start e _ _ n _ => G e ∧ G n
  | .join n => G n
  | .joinOne _ n => G n
  | .overlap ms _ n => (∀ e ∈ ms, G e.1) ∧ G n
  | .create _ _ _ _ n => G n
  | .share _ _ n => G n
  | .close _ _ _ => False
  | .scopeExit _ _ n => G n
  | .atomicBegin _ h n => h.Settled ∧ G n
  | .atomicEnd n => G n
  | .host _ _ _ _ _ n => G n
  | .input _ _ => False
  | .endExecution _ _ _ _ => True

namespace RowReasons

theorem entryWith_caller (g : SourceFn) : (entryWith g).1.caller = none := by
  unfold entryWith
  split <;> rfl

/-- The row of statement `s` evaluates `e` where a starting call may stand: as
the right side of a binding, or as a whole statement [WAIT-3]. -/
def StartsHere (s e : Tree) : Prop :=
  (s.prod = "let_stmt" ∧ ∃ rhs, s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs ∧
      rhs.kids.find? (·.prod == "expr") = some e) ∨
    (s.prod = "expr_stmt" ∧ ∃ c rest, s.kids = c :: rest ∧ e = .node "expr" [c])

/-- The row of statement `s` at `pt`, a point of function `f`, stands as an
accepted source's does. It finds what it joins: at a join point (phases 5 and
6) the statement binds a starting call, and at the join of a return out of an
atomic block (phase 14) the function starts a call as a whole statement
[WAIT-3]. It starts no host function [WAIT-3], is no self-tail call inside an
atomic block and, of an atomic statement, names at most one object that may
change more than once [SHARE-2]. -/
structure RowStands (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) (s : Tree) : Prop where
  binds : pt.phase = 5 ∨ pt.phase = 6 →
    (spawnBinding? s).isSome = true ∧ (blockAt f.body pt.pos.dropLast).isSome = true
  whole : pt.phase = 14 → startsWhole f.body = true
  host : ∀ {e : Tree} {t : CallTarget} {as : List Tree}, StartsHere s e →
    instanceOf? prm src pt.fn (some "spawn") e = some (t, as) → ∀ fn writes ends, t.kind ≠ .host fn writes ends
  tail : s.prod = "return_stmt" → ∀ {e : Tree} {as : List Tree}, s.kids.filter (·.prod == "expr") = [e] →
    tailArgs prm src f e = some as → (atomicAround f.body pt.pos).isSome = true → False
  objects : s.prod = "atomic_stmt" → ∀ ph,
    atomicChoice prm src { pt with phase := ph } (atomicTargets s).length ≠ .error whyTwoObjects

theorem RowStands.choice {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {s : Tree} {why : String}
    (stand : RowStands prm src f pt s) (kind : s.prod = "atomic_stmt")
    (h : atomicChoice prm src pt (atomicTargets s).length = .error why) : why ≠ whyTwoObjects := by
  rintro rfl
  exact stand.objects kind pt.phase h

end RowReasons

end Kernel
