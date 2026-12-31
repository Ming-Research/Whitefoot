module

public import Whitefoot.ContextParts
public import Whitefoot.SourceRowsProof
public import Whitefoot.StuckOwners

/-!
# The reasons and the points a source's rows give

Chapter 12's reasons for a stuck strand are listed in `contextTexts`.
The shape of the code and the exclusion of waiting members rule out
`codeStops`. The other reasons concern starts and their joins, atomic
statements, guards and the reduction of accumulated cells at a site's join
(`joinStops`, `statementStops`, `guardStops`, `reduceStops`).

Each reason a row gives has an owner and lies outside `contextTexts`
(`RowFine`), where the row's
statement stands as an accepted source's does (`RowStands`), given that a
reader's operation table, name resolution and forwarding outcome give no
reason of chapter 12 and none without an owner, and that its instances are as
their declarations say (`ReaderTexts`); and each point a row goes on at is of
the source, of a member of a site, or the launch of one (`SiteCode.Placed`).
`ConcurrencyProof/SourceStops.lean` carries both along an execution.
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
   "a guard that writes, consumes or claims"]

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
by #2186, from the statements that write one, and that a reduced cell holds one
by #2118. -/
def ReductionsAreDefined (c : C) (env : Env) : Prop := NoneStuckFor c env reduceStops

end Stops

/-- A reason with an owner that is none of those a source's code excludes. -/
abbrev Fine (why : String) : Prop := stuckOwner why ≠ none ∧ why ∉ codeStops

/-- The reasons of chapter 12 that no row gives where its statement stands as
an accepted source's does (`RowStands`). The machine gives the others of them,
at the row's control, at a join or at a guard. The third of `guardStops` is a
guard's row's alone (`rowTest`). -/
def machineStops : List String := statementStops ++ guardStops ++ (joinStops ++ reduceStops)

/-- A reason a row of a source's code gives itself. -/
abbrev RowFine (why : String) : Prop := Fine why ∧ why ∉ machineStops

theorem codeStops_contexts : ∀ why ∈ codeStops, stuckOwner why = some .contexts := by decide +kernel

theorem machineStops_contexts : ∀ why ∈ machineStops, stuckOwner why = some .contexts := by decide +kernel

/-- What the reasons a reader's own parameters give are: each has an owner,
and none is chapter 12's, whose texts only the machine and the construct
table's rows give. And what its instances of the functions with no source body
are: the entry of a supplied definition is the first point of no function of
the source, and no member's; and a host function that waits takes a reference,
as each one PRE-2 declares does, so no start calls one [WAIT-3]. -/
structure ReaderTexts (prm : RowParams) (src : Source) : Prop where
  operation : ∀ row targs vs why, prm.operation row targs vs = .error why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  callee : ∀ path why, prm.callee src path = .unresolved why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  outcome : ∀ v why, prm.outcome src v = .error why →
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts
  supplied : ∀ caller at_ t entry, prm.target caller at_ = some t → t.kind = .supplied entry →
    entry.caller = none ∧ entry.phase = 0 ∧ src.fn? entry.fn = none
  host : ∀ caller at_ t fn writes ends, prm.target caller at_ = some t → t.kind = .host fn writes ends →
    t.waits = true → t.referenceParams ≠ []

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

private theorem fine_name (x : String) : RowFine s!"the name {x} is not in scope" :=
  .of_other (other_of_around (b := "the name ") (a := " is not in scope") (by decide +kernel) (by decide +kernel)
    (matches_around _ x _))

private theorem fine_function (x : String) : RowFine s!"no function {x}" := by
  have eq : s!"no function {x}" = "no function " ++ x ++ "" := by
    show "no function " ++ x = "no function " ++ x ++ ""
    simp
  rw [eq]
  exact .of_other (other_of_around (b := "no function ") (a := "") (by decide +kernel) (by decide +kernel)
    (matches_around _ x _))

private theorem fine_instance (x : String) : RowFine s!"no instance of {x} at a call position here" :=
  .of_other (other_of_around (b := "no instance of ") (a := " at a call position here") (by decide +kernel)
    (by decide +kernel) (matches_around _ x _))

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

/-! ## Evaluating operands -/

namespace RowReasons

section Operands

variable {K : Control P → Prop} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat}

theorem ends_writeAll {writes : List (Place × Held)} {next : Row P} (h : RowEnds K RowFine next) :
    RowEnds K RowFine (writeAll writes next) := by
  induction writes with
  | nil => exact h
  | cons w _ ih =>
    obtain ⟨p, v⟩ := w
    exact .write p v _ ih

theorem ends_fromResult {r : Except String Owned} {k : Held → Row P} (hr : ∀ why, r = .error why → RowFine why)
    (hk : ∀ h, RowEnds K RowFine (k h)) : RowEnds K RowFine (fromResult r k) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact .outside why (hr why rfl)

private theorem literal_fine {t : Tok} {why : String} (h : literalValue t = .error why) : RowFine why := by
  unfold literalValue at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

private theorem ends_runBase {held : Bool} {p : KeyedPlace} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) :
    RowEnds K RowFine (withRunBase held p k) := by
  cases held with
  | true => exact .read p.place k hk
  | false => exact hk _

private theorem ends_run {sub? : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (hk : ∀ h, RowEnds K RowFine (k h)) : RowEnds K RowFine (withRun sub? base lo hi k) := by
  simp only [withRun]
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact hk _
    | (apply RowEnds.read; intro)
    | split

private theorem ends_count {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) (h : Held) :
    RowEnds K RowFine (withCount k h) := by
  simp only [withCount]
  split
  · exact hk _
  · exact .outside _ (by decide +kernel)

private theorem ends_entries {k : Place → List Place → Row P} (hk : ∀ q ks, RowEnds K RowFine (k q ks)) (h : Held) :
    RowEnds K RowFine (withEntriesLength k h) := by
  simp only [withEntriesLength]
  split
  · exact hk _ _
  · exact .outside _ (by decide +kernel)

private theorem ends_keyBytes {ps : List Place} {k : Prelude.MapKey → Row P} (hk : ∀ key, RowEnds K RowFine (k key)) :
    RowEnds K RowFine (Row.readKeyBytes ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons p ps ih =>
    refine .read _ _ fun h => ?_
    cases h with
    | owned v =>
      dsimp only
      cases Prelude.KeySet.byte (some v) with
      | some b => exact ih fun key => hk (b :: key)
      | none => exact .outside _ (by decide +kernel)
    | ref | range => exact .outside _ (by decide +kernel)

private theorem ends_mapEntries {p q : KeyedPlace} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) :
    RowEnds K RowFine (Row.mapEntries p.borrowed q.borrowed k) := by
  refine .read _ _ fun h => ?_
  cases h with
  | owned v =>
    dsimp only
    cases Prelude.KeySet.ofOwned v with
    | some keys => exact hk _
    | none => exact .outside _ (by decide +kernel)
  | ref | range => exact .outside _ (by decide +kernel)

private theorem ends_operands (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) :
    (∀ n (k : Held → Row P), (∀ h, RowEnds K RowFine (k h)) →
      RowEnds K RowFine (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : KeyedPlace → Row P), (∀ q, RowEnds K RowFine (k q)) →
      RowEnds K RowFine (withPlace prm src act scope fuel n k)) ∧
    (∀ p ss (k : KeyedPlace → Row P), (∀ q, RowEnds K RowFine (k q)) →
      RowEnds K RowFine (withSteps prm src act scope fuel p ss k)) ∧
    (∀ r (k : Held → Row P), (∀ h, RowEnds K RowFine (k h)) →
      RowEnds K RowFine (withRunOf prm src act scope fuel r k)) ∧
    (∀ h s ss (k : KeyedPlace → Row P), (∀ q, RowEnds K RowFine (k q)) →
      RowEnds K RowFine (withRangeStep prm src act scope fuel h s ss k)) ∧
    (∀ h ss (k : KeyedPlace → Row P), (∀ q, RowEnds K RowFine (k q)) →
      RowEnds K RowFine (withElement prm src act scope fuel h ss k)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [withAtom, withPlace, withSteps, withRunOf, withRangeStep, withElement] <;>
      exact .outside _ (by decide +kernel)
  | succ fuel ih =>
    obtain ⟨atom, place, steps, runOf, range, element⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k hk
      rw [withAtom]
      split
      · split
        · exact hk _
        · exact .outside _ (literal_fine (by assumption))
      · exact place _ _ fun q => .consume q.place k hk
      · rename_i p _
        cases runBorrow? p with
        | none =>
          dsimp only
          cases entriesBorrow? (prm.key src) p with
          | some ends => exact place _ _ fun q => place _ _ fun s => ends_mapEntries hk
          | none =>
            dsimp only
            split
            · split
              · exact place _ _ fun _ => .read _ _ (ends_entries fun q ks => hk (.ref q ks))
              · exact .outside _ (by decide +kernel)
            · split
              · refine place _ _ fun q => ?_
                split
                · refine atom _ _ fun _ => ?_
                  unfold withDescriptor
                  repeat' first
                    | exact .outside _ (by decide +kernel)
                    | exact ends_run hk
                    | refine RowEnds.read _ _ fun _ => ?_
                    | split
                · unfold withDescriptor
                  repeat' first
                    | exact .outside _ (by decide +kernel)
                    | exact ends_run hk
                    | refine RowEnds.read _ _ fun _ => ?_
                    | split
              · exact place _ _ fun q => hk q.borrowed
        | some r => exact runOf _ _ hk
      · repeat' first
          | exact .outside _ (by decide +kernel)
          | exact place _ _ fun q => .read _ _ hk
          | exact place _ _ fun q => .read _ _ (ends_count hk)
          | exact place _ _ fun q => .read _ _ (ends_entries fun _ _ => .read _ _ hk)
          | exact place _ _ fun _ => hk _
          | exact runOf _ _ (ends_count hk)
          | split
      · exact .outside _ (by decide +kernel)
    · intro n k hk
      rw [withPlace]
      split
      · split
        · exact steps _ _ _ hk
        · exact .outside _ (fine_name _)
      · exact .outside _ (by decide +kernel)
    · intro p ss k hk
      cases ss with
      | nil =>
        rw [withSteps]
        exact hk p
      | cons s rest =>
        simp only [withSteps, withSlot]
        repeat' first
          | exact .outside _ (by decide +kernel)
          | exact steps _ _ _ hk
          | exact range _ _ _ _ hk
          | exact element _ _ _ hk
          | (apply RowEnds.read; intro)
          | (apply ends_keyBytes; intro)
          | (apply atom; intro)
          | split
    · intro r k hk
      rw [withRunOf]
      exact place _ _ fun q => ends_runBase fun base => atom _ _ fun lo => atom _ _ fun hi => ends_run hk
    · intro h s ss k hk
      rw [withRangeStep]
      split
      · exact atom _ _ fun lo => atom _ _ fun hi => ends_run fun run => element _ _ _ hk
      · exact .outside _ (by decide +kernel)
    · intro h ss k hk
      cases ss with
      | nil =>
        rw [withElement]
        exact .outside _ (by decide +kernel)
      | cons s rest =>
        rw [withElement]
        repeat' first
          | exact .outside _ (by decide +kernel)
          | exact steps _ _ _ hk
          | (apply atom; intro)
          | split

theorem ends_withAtom {n : Tree} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) :
    RowEnds K RowFine (withAtom prm src act scope fuel n k) :=
  (ends_operands prm src act scope fuel).1 n k hk

theorem ends_withPlace {n : Tree} {k : KeyedPlace → Row P} (hk : ∀ q, RowEnds K RowFine (k q)) :
    RowEnds K RowFine (withPlace prm src act scope fuel n k) :=
  (ends_operands prm src act scope fuel).2.1 n k hk

theorem ends_withHandles {ps : List Tree} {k : List ObjId → Row P} (hk : ∀ os, RowEnds K RowFine (k os)) :
    RowEnds K RowFine (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk []
  | cons p ps ih =>
    rw [withHandles]
    refine ends_withPlace fun q => .read _ _ fun h => ?_
    split
    · exact ih fun os => hk (_ :: os)
    · exact .outside _ (by decide +kernel)

theorem ends_withAtoms {ns : List Tree} {k : List Held → Row P} (hk : ∀ hs, RowEnds K RowFine (k hs)) :
    RowEnds K RowFine (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil =>
    rw [withAtoms]
    exact hk []
  | cons n ns ih =>
    rw [withAtoms]
    exact ends_withAtom fun v => ih fun vs => hk (v :: vs)

theorem ends_withArgs {args : List (String × Tree)} {k : List (String × Held) → Row P}
    (hk : ∀ hs, RowEnds K RowFine (k hs)) : RowEnds K RowFine (withArgs prm src act scope fuel args k) := by
  unfold withArgs
  exact ends_withAtoms fun _ => hk _

theorem resolveCall_fine (texts : ReaderTexts prm src) {call : Tree} {why : String}
    (h : resolveCall prm src call = .unresolved why) : RowFine why := by
  unfold resolveCall at h
  split at h
  · exact .of_other (texts.callee _ _ h)
  · cases h
    decide +kernel

theorem ends_withExpr (texts : ReaderTexts prm src) {e : Tree} {k : Held → Row P}
    (hk : ∀ h, RowEnds K RowFine (k h)) : RowEnds K RowFine (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact hk _
    | exact ends_withAtom hk
    | exact ends_fromResult (fun _ eq => .of_other (texts.operation _ _ _ _ eq)) hk
    | exact .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ (hk _))
    | (apply ends_withAtoms; intro)
    | exact .outside _ (resolveCall_fine texts (by assumption))
    | exact .outside _ (fine_instance _)
    | split

theorem ends_withExprs (texts : ReaderTexts prm src) {es : List Tree} {k : List Held → Row P}
    (hk : ∀ hs, RowEnds K RowFine (k hs)) : RowEnds K RowFine (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil =>
    rw [withExprs]
    exact hk []
  | cons e es ih =>
    rw [withExprs]
    exact ends_withExpr texts fun h => ih fun hs => hk (h :: hs)

private theorem passArgs_fine : ∀ {ps : List (String × PassMode)} {hs : List Held} {why : String},
    passArgs ps hs = .error why → RowFine why
  | [], [], _, h => by cases h
  | [], _ :: _, _, h => by
    cases h
    decide +kernel
  | _ :: _, [], _, h => by
    cases h
    decide +kernel
  | (x, mode) :: ps, v :: hs, why, h => by
    rw [passArgs] at h
    split at h
    · rename_i rest
      cases h
      exact passArgs_fine rest
    · split at h
      all_goals first
        | (cases h; done)
        | (cases h; decide +kernel)

theorem ends_withPassed {ps : List (String × PassMode)} {hs : List Held} {k : List (String × Held) → Row P}
    (hk : ∀ args, RowEnds K RowFine (k args)) : RowEnds K RowFine (withPassed ps hs k) := by
  unfold withPassed
  split
  · exact hk _
  · exact .outside _ (passArgs_fine (by assumption))

theorem ends_takeUpdated {place : Tree} {moves : Bool} {enter : Place → Held → Row P}
    (hk : ∀ q h, RowEnds K RowFine (enter q h)) :
    RowEnds K RowFine (takeUpdated prm src act scope fuel place moves enter) := by
  unfold takeUpdated
  refine ends_withPlace fun q => ?_
  split
  · exact .consume _ _ (hk q.place)
  · exact .read _ _ (hk q.place)

theorem ends_takeOne {p : Place} {copy : Option Bool} {k : Held → Row P} (hk : ∀ h, RowEnds K RowFine (k h)) :
    RowEnds K RowFine (takeOne p copy k) := by
  cases copy with
  | none => exact .outside _ (by decide +kernel)
  | some copy =>
    cases copy with
    | false => exact .consume _ _ hk
    | true => exact .read _ _ hk

theorem ends_takeHeld {ps : List (Place × Option Bool)} {k : List Held → Row P}
    (hk : ∀ hs, RowEnds K RowFine (k hs)) : RowEnds K RowFine (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons e ps ih => exact ends_takeOne fun _ => ih fun _ => hk _

theorem ends_ite {c : Prop} [Decidable c] {a b : Row P} (yes : RowEnds K RowFine a) (no : RowEnds K RowFine b) :
    RowEnds K RowFine (if c then a else b) := by
  split
  · exact yes
  · exact no

theorem ends_propagateCont {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (ho : ∀ v why, outcome v = .error why → RowFine why)
    (hok : ∀ x, RowEnds K RowFine (onOk x)) (herr : ∀ h, RowEnds K RowFine (onErr h)) (h : Held) :
    RowEnds K RowFine (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split
    · exact hok _
    · exact herr _
    · exact .outside _ (ho _ _ (by assumption))
  | ref _ => exact .outside _ (by decide +kernel)
  | range _ _ => exact .outside _ (by decide +kernel)

private theorem selectArm_fine {arms : List Tree} {v : Owned} {why : String}
    (h : selectArm prm src arms v = .error why) : RowFine why := by
  unfold selectArm at h
  dsimp only at h
  split at h
  · rename_i r hit
    subst h
    obtain ⟨⟨i, a⟩, _, given⟩ := List.exists_of_findSome?_eq_some hit
    dsimp only at given
    repeat' split at given
    all_goals first
      | (cases given; done)
      | (cases given; decide +kernel)
  · split at h
    · cases h
    · cases h
      decide +kernel

/-! ## An atomic statement's header -/

private theorem atomicChoice_fine {pt : SourcePt} {n : Nat} {why : String}
    (h : atomicChoice prm src pt n = .error why) (apart : why ≠ whyTwoObjects) : RowFine why := by
  unfold atomicChoice at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)
    | (cases h; exact absurd rfl apart)

theorem rowTest_fine {K : Control Bool → Prop} {row : Row Bool} (h : RowEnds K RowFine row) : (rowTest row).Fine := by
  have refused : RowFine "a guard that writes, consumes or claims" ∨
      "a guard that writes, consumes or claims" ∈ guardStops := .inr (by decide +kernel)
  induction h with
  | read p k _ ih => exact fun h => ih h
  | consume p k _ _ => exact refused
  | write p v n _ _ => exact refused
  | claim p u k _ _ => exact refused
  | outside why fine => exact .inl fine
  | finish c _ => cases c <;> first | exact True.intro | exact refused

theorem atomicHeader_settled (texts : ReaderTexts prm src) {pt : SourcePt} {pi : PosInfo}
    {readOnly : Bool} {beside : List ObjId} :
    ({ atomicHeader prm src pt act pi readOnly with beside } : Atomic).Settled := by
  refine ⟨rfl, fun _ => ?_⟩
  simp only [atomicHeader]
  split
  · refine rowTest_fine (K := fun _ => True) (ends_withExpr texts fun h => ?_)
    repeat' first
      | exact .finish _ True.intro
      | exact .outside _ (by decide +kernel)
      | split
  · exact True.intro

end Operands

/-! ## The construct table's rows

`mk` makes a code's points of the source's. Every point a construct row goes
on at has no saved caller. -/

theorem entryWith_caller (g : SourceFn) : (entryWith g).1.caller = none := by
  unfold entryWith
  split <;> rfl

private theorem entry_caller {g : SourceFn} {e : SourcePt} {ps : List Passed} (h : entryWith g = (e, ps)) :
    e.caller = none := by
  have none := entryWith_caller g
  rw [h] at none
  exact none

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

section Rows

variable {G : P → Prop} {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source}
  {act : ActId} {scope : List (String × String)} {fuel : Nat}

private theorem resume_map {A : Type} {g : A → P} {o : Option A} {r : P} (h : o.map g = some r)
    (hg : ∀ a, G (g a)) : G r := by
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hg a

private theorem resume_some {q r : P} (h : some q = some r) (hq : G q) : G r := by
  cases h
  exact hq

theorem ends_callRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {g : SourceFn}
    {as : List (String × Tree)} {dests : List Place} {resume : Option P} (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (callRow mk prm src act scope fuel g as dests resume) := by
  have plain := entryWith_caller g
  cases entry : entryWith g with
  | mk e ps =>
    rw [entry] at plain
    unfold callRow
    apply ends_withArgs
    intro args
    cases resume with
    | none => exact .outside _ (by decide +kernel)
    | some r =>
      simp only [entry]
      exact .finish _ ⟨good _ _ plain, hr r rfl⟩

private theorem ends_updateRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {u : UpdateCall}
    {resume : Option P} (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (updateRow mk prm src act scope fuel u resume) := by
  unfold updateRow
  refine ends_takeUpdated fun q v => ends_withArgs fun args => ?_
  cases resume with
  | none => exact .outside _ (by decide +kernel)
  | some r => exact .finish _ ⟨good _ _ (entryWith_caller _), hr r rfl⟩

/-- A supplied definition's entry is no member's. -/
abbrev PlainEntry (t : CallTarget) : Prop := ∀ entry, t.kind = .supplied entry → entry.caller = none

private theorem instance_plain (texts : ReaderTexts prm src) {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) : PlainEntry t := by
  obtain ⟨at_, given⟩ := instanceOf?_target h
  exact fun entry kind => (texts.supplied _ _ _ _ given kind).1

private theorem bound_plain (texts : ReaderTexts prm src) {caller : String} {marked : Option String}
    {o : Option Tree} {t : CallTarget} {as : List Tree}
    (h : (o.bind fun c => instanceOf? prm src caller marked (.node "expr" [c])) = some (t, as)) : PlainEntry t := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp h
  exact instance_plain texts found

private theorem update_plain (texts : ReaderTexts prm src) {caller : String} {s : Tree} {u : TargetUpdate}
    (h : targetUpdateOf? prm src caller s = some u) : PlainEntry u.target := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i found
    obtain ⟨e, _, found⟩ := Option.bind_eq_some_iff.mp found
    split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact instance_plain texts found
    · cases h
  · cases h

private theorem ends_enterTarget (good : ∀ q ps, q.caller = none → G (mk q ps)) {t : CallTarget}
    (plain : PlainEntry t) {hs : List Held} {dest : Place} {resume : Option P}
    (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (enterTarget mk t hs dest resume) := by
  unfold enterTarget
  refine ends_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _ (by decide +kernel)
  | some r =>
    have back := hr r rfl
    cases kind : t.kind with
    | supplied entry => exact .finish _ ⟨good _ _ (plain entry kind), back⟩
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _ (by decide +kernel)
        | exact .finish _ back
        | exact .finish _ True.intro
        | split

private theorem ends_targetRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {t : CallTarget}
    (plain : PlainEntry t) {as : List Tree} {dest : Place} {resume : Option P}
    (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (targetRow mk prm src act scope fuel t as dest resume) :=
  ends_withAtoms fun _ => ends_enterTarget good plain hr

private theorem ends_targetUpdateRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {u : TargetUpdate}
    (plain : PlainEntry u.target) {resume : Option P} (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (targetUpdateRow mk prm src act scope fuel u resume) := by
  unfold targetUpdateRow
  exact ends_takeUpdated fun _ _ => ends_withAtoms fun _ => ends_enterTarget good plain hr

private theorem ends_startTargetRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {t : CallTarget}
    (plain : PlainEntry t) (own : ∀ fn writes ends, t.kind ≠ .host fn writes ends) {as : List Tree}
    {dest : Option Place} {resume : Option P} (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (startTargetRow mk prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine ends_withAtoms fun hs => ends_withPassed fun args => ?_
  split
  · exact .outside _ (by decide +kernel)
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _ (by decide +kernel)
      | some r => exact .finish _ ⟨good _ _ (plain entry kind), hr r rfl⟩
    | host fn writes ends => exact absurd kind (own _ _ _)

private theorem ends_tailRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {info : PosLookup} {pt : SourcePt}
    {f : SourceFn} {as : List Tree} :
    RowEnds (Control.Settled G) RowFine (tailRow mk prm src info pt act scope fuel f as) := by
  unfold tailRow
  exact ends_withAtoms fun _ => ends_withPassed fun _ => .finish _ (good _ _ (entryWith_caller _))

private theorem ends_apply {op : ObjectOp} {h : Held} {dest : Place} {next : P} (hn : G next) :
    RowEnds (Control.Settled G) RowFine (op.apply h dest next) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact .finish _ hn
    | (apply RowEnds.read; intro)
    | split

private theorem ends_edge (good : ∀ q ps, q.caller = none → G (mk q ps)) {info : PosLookup} {f : SourceFn}
    {pos : SPos} {ph : Nat} {established : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {own : List String} :
    RowEnds (Control.Settled G) RowFine (edge mk prm info f act pos ph established target first own) := by
  unfold edge
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact .finish _ (good _ _ rfl)
    | dsimp only
    | split

set_option maxHeartbeats 8000000 in
private theorem stmtRow_ends (texts : ReaderTexts prm src) (good : ∀ q ps, q.caller = none → G (mk q ps))
    (info : PosLookup) {pt : SourcePt} (plain : pt.caller = none) (f : SourceFn) (pi : PosInfo)
    (stand : RowStands prm src f pt pi.stmt) :
    RowEnds (Control.Settled G) RowFine (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn]
  refine ends_ite (ends_edge good) ?_
  -- Each alternative first matches the row's head without unfolding, so that
  -- one that does not apply fails at once.
  repeat' first
    | (with_reducible refine .outside _ ?_
       first
         | decide +kernel
         | exact selectArm_fine (by assumption)
         | exact atomicChoice_fine (by assumption) (stand.choice (by assumption) (by assumption)))
    | (with_reducible refine .finish _ ?_
       first
         | exact True.intro
         | exact good _ _ (by first | rfl | exact plain)
         | exact ⟨atomicHeader_settled texts, good _ _ rfl⟩
         | exact ⟨good _ _ (entry_caller (by assumption)), resume_map (by assumption) fun _ => good _ _ rfl⟩
         | exact ⟨good _ _ (entryWith_caller _), resume_map (by assumption) fun _ => good _ _ rfl⟩)
    | with_reducible exact ends_edge good
    | with_reducible exact ends_tailRow good
    | (with_reducible refine ends_targetRow good ?_ ?_
       · first
           | exact instance_plain texts (by assumption)
           | exact bound_plain texts (by assumption)
       · first
           | exact fun _ eq => resume_some eq (good _ _ (by first | rfl | exact plain))
           | exact fun _ eq => resume_map eq fun _ => good _ _ (by first | rfl | exact plain))
    | (with_reducible refine ends_startTargetRow good ?_ ?_ ?_
       · exact instance_plain texts (by assumption)
       · first
           | exact stand.host (.inl ⟨by assumption, _, by assumption, by assumption⟩) (by assumption)
           | exact stand.host (.inr ⟨by assumption, _, _, by assumption, rfl⟩) (by assumption)
       · exact fun _ eq => resume_map eq fun _ => good _ _ (by first | rfl | exact plain))
    | (with_reducible refine ends_targetUpdateRow good ?_ ?_
       · exact update_plain texts (by assumption)
       · exact fun _ eq => resume_map eq fun _ => good _ _ rfl)
    | (with_reducible refine ends_callRow good ?_
       first
         | exact fun _ eq => resume_some eq (good _ _ (by first | rfl | exact plain))
         | exact fun _ eq => resume_map eq fun _ => good _ _ (by first | rfl | exact plain))
    | (with_reducible refine ends_updateRow good ?_
       exact fun _ eq => resume_map eq fun _ => good _ _ rfl)
    | (with_reducible refine ends_apply ?_
       first
         | exact good _ _ (by first | rfl | exact plain)
         | exact resume_map (by assumption) fun _ => good _ _ rfl
         | exact resume_some (by assumption) (good _ _ (by first | rfl | exact plain)))
    | (with_reducible refine ends_propagateCont (fun v why eq => .of_other (texts.outcome v why eq)) ?_ ?_ _ <;>
         intro)
    | with_reducible refine ends_writeAll ?_
    | with_reducible refine .write _ _ _ ?_
    | (with_reducible refine ends_takeHeld ?_; intro)
    | (with_reducible refine ends_takeOne ?_; intro)
    | (with_reducible refine .consume _ _ ?_; intro)
    | (with_reducible refine .read _ _ ?_; intro)
    | (with_reducible refine ends_withArgs ?_; intro)
    | (with_reducible refine ends_withHandles ?_; intro)
    | (with_reducible refine ends_withPlace ?_; intro)
    | (with_reducible refine ends_withAtom ?_; intro)
    | (with_reducible refine ends_withExpr texts ?_; intro)
    | (with_reducible refine ends_withExprs texts ?_; intro)
    | dsimp only
    | split
  -- A join point stands at its start, a join of whole statements in a function
  -- that starts one, and a self-tail call in no atomic block.
  all_goals
    exfalso
    first
      | exact stand.tail (by assumption) (by assumption) (by assumption) (by assumption)
      | (have starts := stand.whole (by assumption)
         contradiction)
      | (obtain ⟨start, block⟩ := stand.binds (by first | exact .inl (by assumption) | exact .inr (by assumption))
         obtain ⟨⟨x, ck⟩, start⟩ := Option.isSome_iff_exists.1 start
         obtain ⟨ss, block⟩ := Option.isSome_iff_exists.1 block
         simp_all <;> (rename_i no; exact no _ _ _ _ rfl rfl rfl rfl))

private theorem holdRow_ends (good : ∀ q ps, q.caller = none → G (mk q ps)) {pt : SourcePt}
    (plain : pt.caller = none) (pi : PosInfo) (m : PartMove) (second : Nat) :
    RowEnds (Control.Settled G) RowFine (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _ (by decide +kernel)
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ (good _ _ plain)
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact ends_withAtom fun v => .write _ v _ ih

private theorem listRow_ends (texts : ReaderTexts prm src) (good : ∀ q ps, q.caller = none → G (mk q ps))
    {pt : SourcePt} (plain : pt.caller = none) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    RowEnds (Control.Settled G) RowFine (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact holdRow_ends good plain pi _ _
    | (with_reducible refine ends_targetRow good ?_ ?_
       · exact instance_plain texts (by assumption)
       · exact fun _ eq => resume_some eq (good _ _ plain))
    | exact ends_callRow good fun _ eq => resume_some eq (good _ _ plain)
    | exact ends_apply (good _ _ plain)
    | exact .write _ _ _ (.finish _ (good _ _ plain))
    | (apply ends_withAtom; intro)
    | (refine ends_withExpr texts ?_; intro)
    | dsimp only
    | split

/-- The row at a point of the source without a saved caller. -/
theorem sourceRowWith_ends (texts : ReaderTexts prm src) (good : ∀ q ps, q.caller = none → G (mk q ps))
    (info : PosLookup) {pt : SourcePt} (plain : pt.caller = none)
    (stands : ∀ {f pi s}, src.fn? pt.fn = some f → info f pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) → RowStands prm src f pt s)
    (act : ActId) :
    RowEnds (Control.Settled G) RowFine (sourceRowWith mk prm src info pt act) := by
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, plain, hf]
    refine .outside _ ?_
    split
    · decide +kernel
    · exact fine_function _
  | some f =>
    cases hi : info f pt.pos with
    | none =>
      simp only [sourceRowWith, plain, hf, hi]
      exact .outside _ (by decide +kernel)
    | some pi =>
      cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
      | some found =>
        obtain ⟨es, i, second⟩ := found
        simp only [sourceRowWith, plain, hf, hi, stage]
        exact listRow_ends texts good plain pi es i second
      | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, hf, hi, stage, moves]
        exact stmtRow_ends texts good info plain f pi (stands hf hi (.inl rfl))
      | some m =>
        by_cases start : pt.phase = 0
        · simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_left start]
          exact holdRow_ends good plain pi m _
        · have here := stands hf hi (.inr ⟨m, moves, rfl⟩)
          have stand : RowStands prm src f { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase }
              m.stmt := by
            by_cases second : pt.phase = afterPartMove
            · rw [ite_eq_left second]
              refine ⟨fun h => ?_, fun h => ?_, here.host, here.tail, here.objects⟩
              · have h : (0 : Nat) = 5 ∨ (0 : Nat) = 6 := h
                omega
              · have h : (0 : Nat) = 14 := h
                omega
            · rw [ite_eq_right second]
              exact here
          have row := stmtRow_ends (act := act) texts good info
            (pt := { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase }) plain f
            { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope } stand
          simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_right start]
          simpa only [plain] using row

end Rows

/-! ## The rows of a code with sites -/

theorem ends_mono {K K' : Control P → Prop} {out : String → Prop} (h : ∀ c, K c → K' c) {row : Row P}
    (ends : RowEnds K out row) : RowEnds K' out row := by
  induction ends with
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | write p v n _ ih => exact .write _ _ _ ih
  | claim p u k _ ih => exact .claim _ _ _ ih
  | outside why hw => exact .outside why hw
  | finish c hc => exact .finish _ (h c hc)

/-- What the launch makes an entry of: a call launched outside any member, and
otherwise a member that runs the statement's rows. -/
theorem siteMember_entry {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn}
    {inside : Option MemberAt} {act : ActId} {refs : List (String × Held)} {p : SPos}
    {e : SourcePt × List (String × Held)} (h : siteMember prm src s f inside act refs p = .ok e) :
    ∃ pi, posInfo f p = some pi ∧
      ((callStatement prm src pi.stmt = true ∧ partMove? pi.scope pi.stmt = none ∧ e.1 = s.entry act p) ∨
        e.1 = (runMember s.fn f inside act p pi (refs.map (·.1))).next { fn := s.fn, pos := p }) := by
  unfold siteMember at h
  split at h
  · cases h
  · rename_i pi info
    refine ⟨pi, info, ?_⟩
    split at h
    · cases h
    · rename_i moves
      split at h
      · cases h
      · split at h
        · rename_i shape
          cases h
          exact .inl ⟨(Bool.and_eq_true_iff.mp shape).2, moves, rfl⟩
        · cases h
          exact .inr rfl

theorem mapM_ok_each {A B E : Type} {f : A → Except E B} :
    ∀ {l : List A}, (∀ x ∈ l, ∃ y, f x = .ok y) →
      ∃ ys, l.mapM f = .ok ys ∧ ∀ y ∈ ys, ∃ x ∈ l, f x = .ok y
  | [], _ => ⟨[], by rw [List.mapM_nil]; rfl, by simp⟩
  | x :: l, h => by
    obtain ⟨y, first⟩ := h x List.mem_cons_self
    obtain ⟨ys, more, each⟩ := mapM_ok_each fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, by rw [List.mapM_cons, first, more]; rfl, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, first⟩
    · obtain ⟨w, hw, eq⟩ := each z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, eq⟩

end RowReasons

open RowReasons

/-- Whether the statement at a position is a member of a run, and a call that
moves no part of a binding. -/
def SiteCode.callHeld (c : SiteCode) (fn : String) (p : SPos) : Bool :=
  c.inRun fn p && ((c.base.source.fn? fn).bind fun f => posInfo f p).any fun pi =>
    callStatement c.base.params c.base.source pi.stmt && (partMove? pi.scope pi.stmt).isNone

/-- A point of an execution of a code with sites: one of the source, the entry
or the return of a call that is a member, a point of another member of a site
of the code, or a point that launches a site with what its members are given.
-/
def SiteCode.Placed (c : SiteCode) (pt : SourcePt) : Prop :=
  match pt.caller with
  | none => True
  | some (.call _) => (pt.phase = 0 ∨ pt.returnsMember = true) ∧ c.callHeld pt.fn pt.pos = true
  | some (.member w) => c.hasMember w = true
  | some (.launch _ _ inside) => (c.siteAt pt).isSome = true ∧ ∀ w, inside = some w → c.hasMember w = true

namespace RowReasons

variable {c : SiteCode}

private theorem placed_source {pt : SourcePt} (h : pt.caller = none) : c.Placed pt := by
  unfold SiteCode.Placed
  rw [h]
  exact True.intro

/-- A point of the source, or the launch of a counted loop outside any member:
what the rows of a member are made from. -/
def Bare (c : SiteCode) (pt : SourcePt) : Prop :=
  pt.caller = none ∨ ∃ range refs, pt.caller = some (.launch range refs none) ∧ (c.siteAt pt).isSome = true

theorem Bare.placed {pt : SourcePt} (h : Bare c pt) : c.Placed pt := by
  rcases h with none | ⟨_, _, role, site⟩
  · exact placed_source none
  · unfold SiteCode.Placed
    rw [role]
    exact ⟨site, fun _ no => nomatch no⟩

/-- A launch's site does not depend on the member the loop stands in. -/
theorem siteAt_inside {pt : SourcePt} {range : Option (Int × Int)} {refs : List (String × Held)}
    {inside inside' : Option MemberAt} (role : pt.caller = some (.launch range refs inside)) :
    c.siteAt { pt with caller := some (.launch range refs inside') } = c.siteAt pt := by
  unfold SiteCode.siteAt
  congr 1
  funext s
  rw [role]
  cases s.form <;> cases range <;> rfl

private theorem next_placed {w : MemberAt} (hw : c.hasMember w = true) {q : SourcePt} (h : Bare c q) :
    c.Placed (w.next q) := by
  unfold MemberAt.next
  split
  · rcases h with none | ⟨range, refs, role, site⟩
    · simp only [none]
      exact hw
    · simp only [role]
      refine ⟨?_, fun _ eq => by cases eq; exact hw⟩
      rw [siteAt_inside role]
      exact site
  · exact hw

private theorem test_fine (w : MemberAt) (own : ActId) : ∀ {t : Test}, t.Fine → (w.test own t).Fine
  | .read _ _, h => fun v => test_fine w own (h v)
  | .result _, _ => True.intro
  | .outside _, h => h

private theorem control_placed {w : MemberAt} (hw : c.hasMember w = true) (own : ActId) {ctl : Control SourcePt}
    (h : ctl.Settled (Bare c)) (entries : ∀ e as dests r, ctl = .call e as dests r → c.Placed e) :
    (w.control own ctl).Settled c.Placed := by
  cases ctl with
  | goto _ | join _ | joinOne _ _ | create _ _ _ _ _ | share _ _ _ | scopeExit _ _ _ | atomicEnd _ =>
    exact next_placed hw h
  | ret _ => exact True.intro
  | call _ _ _ _ => exact ⟨entries _ _ _ _ rfl, next_placed hw h.2⟩
  | start _ _ _ _ _ => exact ⟨h.1.placed, next_placed hw h.2⟩
  | overlap ms cells next =>
    obtain ⟨members, after⟩ := h
    refine ⟨fun e he => ?_, next_placed hw after⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact next_placed hw (members x hx)
  | atomicBegin _ header _ =>
    obtain ⟨⟨words, tests⟩, after⟩ := h
    refine ⟨⟨?_, fun vs => test_fine w own (tests vs)⟩, next_placed hw after⟩
    show header.words.map _ = []
    rw [words]
    rfl
  | host _ _ _ _ _ _ => exact next_placed hw h
  | tail _ _ _ => exact Bare.placed h
  | endExecution _ _ _ _ => exact True.intro
  | close _ _ _ | input _ _ => exact h.elim

theorem isLoop_site {fn : String} {q : SPos} (h : c.isLoop fn q = true) (phase : Nat) (range : Int × Int)
    (refs : List (String × Held)) (inside : Option MemberAt) :
    (c.siteAt { fn, pos := q, phase, caller := some (.launch (some range) refs inside) }).isSome = true := by
  unfold SiteCode.isLoop at h
  obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at at_
  unfold SiteCode.siteAt
  rw [List.find?_isSome]
  refine ⟨s, hs, ?_⟩
  obtain ⟨⟨fnEq, form⟩, first⟩ := at_
  cases kind : s.form with
  | run => exact absurd kind form
  | loop | certified => simp [fnEq, first]

private theorem readRefs_ends {K : Control SourcePt → Prop} {out : String → Prop} (home : String → ActId)
    {k : List (String × Held) → Row SourcePt} (rest : ∀ refs, RowEnds K out (k refs)) :
    ∀ (names : List String) (read : List (String × Held)), RowEnds K out (readRefs home names read k)
  | [], read => rest read
  | _ :: names, _ => .read _ _ fun _ => readRefs_ends home rest names _

theorem plainRow_ends (texts : ReaderTexts c.base.params c.base.source) {pt : SourcePt}
    (plain : pt.caller = none)
    (stands : ∀ f pi s, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
        RowStands c.base.params c.base.source f pt s) (act : ActId) :
    RowEnds (Control.Settled (Bare c)) RowFine (c.plainRow pt act) := by
  have source : RowEnds (Control.Settled (Bare c)) RowFine
      (sourceRowOf c.base.params c.base.source posInfo pt act) :=
    sourceRowWith_ends (mk := fun q _ => q) texts (fun _ _ none => .inl none) posInfo plain (stands _ _ _) act
  unfold SiteCode.plainRow
  split
  · exact source
  · split
    · rename_i loop
      have loop := (Bool.and_eq_true_iff.mp loop).2
      unfold loopHeaderRow
      split
      · exact .outside _ (by decide +kernel)
      · refine .read _ _ fun _ => .read _ _ fun _ => ?_
        split
        · split
          · exact readRefs_ends _ (fun _ => .finish _ (.inr ⟨_, _, rfl, isLoop_site loop _ _ _ _⟩)) _ _
          · exact .finish _ (.inl plain)
        · exact .outside _ (by decide +kernel)
    · split
      · unfold loopEndRow
        split
        · exact .outside _ (by decide +kernel)
        · refine .read _ _ fun _ => ?_
          split
          · exact .write _ _ _ (.finish _ (.inl plain))
          · exact .outside _ (by decide +kernel)
      · split
        · exact ends_edge (mk := fun q _ => q) fun _ _ none => .inl none
        · exact source

/-- The reader's parameters give the same texts where a member's marks displace
no value. -/
theorem marking_texts (texts : ReaderTexts c.base.params c.base.source) :
    ReaderTexts c.marking.base.params c.marking.base.source :=
  ⟨texts.operation, texts.callee, texts.outcome, texts.supplied, texts.host⟩

/-- And a statement stands there as it does in the source. -/
theorem marking_stands {f : SourceFn} {pt : SourcePt} {s : Tree}
    (h : RowStands c.base.params c.base.source f pt s) :
    RowStands c.marking.base.params c.marking.base.source f pt s :=
  ⟨h.binds, h.whole, h.host, h.tail, h.objects⟩

theorem inRun_of {s : SourceSite} (hs : s ∈ c.sites) (form : s.form = .run) {p : SPos}
    (hp : p ∈ s.positions) : c.inRun s.fn p = true :=
  List.any_eq_true.mpr ⟨s, hs, by simp [form, hp]⟩

private theorem backTo_placed {inside : Option MemberAt} (held : ∀ w, inside = some w → c.hasMember w = true)
    {q : SourcePt} (h : q.caller = none) : c.Placed (backTo inside q) := by
  cases inside with
  | none => exact placed_source h
  | some w => exact next_placed (held w rfl) (.inl h)

/-- A member a launching point stands in is one of the code. -/
theorem inside_held {pt : SourcePt} (placed : c.Placed pt) :
    ∀ w, pt.inside = some w → c.hasMember w = true := by
  intro w here
  unfold SourcePt.inside at here
  unfold SiteCode.Placed at placed
  split at here
  · rename_i role
    cases here
    simpa only [role] using placed
  · rename_i role
    simp only [role] at placed
    exact placed.2 w here
  · cases here

/-- A run launches from the point its references have been read at. -/
theorem relaunch_site {s : SourceSite} {pt : SourcePt} (site : c.siteAt pt = some s) (form : s.form = .run)
    (refs : List (String × Held)) :
    (c.siteAt { pt with caller := some (.launch none refs pt.inside) }).isSome = true := by
  unfold SiteCode.siteAt
  rw [List.find?_isSome]
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true] at at_
  exact ⟨s, List.mem_of_find?_eq_some site, by simp [form, at_.1.1, at_.1.2, SiteCode.siteAt_run site form]⟩

/-- The row of a site launches it, or goes on to the point that holds what its
members are given. -/
theorem siteRow_controls {s : SourceSite} {pt : SourcePt} (site : c.siteAt pt = some s) (act : ActId) :
    RowFinishes (fun ctl => (∃ ms cells next, ctl = .overlap ms cells next) ∨
      ∃ refs, ctl = .goto { pt with caller := some (.launch none refs pt.inside) } ∧
        (c.siteAt { pt with caller := some (.launch none refs pt.inside) }).isSome = true)
      (siteRow c.base.params c.base.source s pt act) := by
  unfold siteRow
  split
  · exact .outside _
  · split
    · rename_i form
      split
      · split
        · exact .outside _
        · split
          · exact .outside _
          · exact .finish _ (.inl ⟨_, _, _, rfl⟩)
      · exact readRefs_finishes _ (fun refs => .finish _ (.inr ⟨refs, rfl, relaunch_site site form refs⟩)) _ _
    · split
      · exact .finish _ (.inl ⟨_, _, _, rfl⟩)
      · exact .outside _

private theorem siteRow_ends (formed : SitesFormed c) {s : SourceSite} {pt : SourcePt} (site : c.siteAt pt = some s)
    (placed : c.Placed pt) (act : ActId) :
    RowEnds (Control.Settled c.Placed) RowFine (siteRow c.base.params c.base.source s pt act) := by
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have held := inside_held placed
  obtain ⟨f, fn, _, sound⟩ := formed s hs
  have loop : s.form ≠ .run → RowEnds (Control.Settled c.Placed) RowFine (siteRow c.base.params c.base.source s pt act) := by
    intro form
    have region : ∀ pi, c.hasMember (loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))) = true := by
      intro pi
      unfold SiteCode.hasMember loopMember
      rw [Bool.or_eq_true]
      right
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, beq_self_eq_true, Bool.true_and,
        List.dropLast_concat]
      exact List.any_eq_true.mpr ⟨s, hs, by simp [form]⟩
    have row : RowEnds (Control.Settled c.Placed) RowFine
        (match posInfo f s.first, enterWith f.body s.first 0, pt.caller with
          | some pi, some (first, _), some (.launch (some (lower, upper)) _ _) =>
            let w := loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))
            .finish (.overlap ((List.range (upper - lower).toNat).map fun (k : Nat) =>
                (w.next { fn := s.fn, pos := first.1, phase := first.2 },
                  (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lower + k))) :: (w.inputs ++ pt.refs)))
              (s.launchCells c.base.params c.base.source pt act)
              (backTo pt.inside { fn := s.fn, pos := s.first, phase := loopLaunchPhase }))
          | _, _, _ => .outside whyNormalExit) := by
      split
      · refine .finish _ ⟨fun e he => ?_, backTo_placed held rfl⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact next_placed (region _) (.inl rfl)
      · exact .outside _ (by decide +kernel)
    cases kind : s.form with
    | run => exact absurd kind form
    | loop | certified =>
      simp only [siteRow, fn, kind]
      exact row
  by_cases form : s.form = .run
  · simp only [form] at sound
    obtain ⟨ms, launch, each⟩ := mapM_ok_each (sound.2.2.1 pt.inside act pt.refs)
    simp only [siteRow, fn, form, launch]
    split
    rotate_left
    · refine readRefs_ends _ (fun refs => .finish _ ?_) _ _
      show (c.siteAt { pt with caller := some (.launch none refs pt.inside) }).isSome = true ∧
        ∀ w, pt.inside = some w → c.hasMember w = true
      exact ⟨relaunch_site site form refs, held⟩
    split
    · exact .outside _ (by decide +kernel)
    · refine .finish _ ⟨fun e he => ?_, backTo_placed held rfl⟩
      obtain ⟨p, hp, eq⟩ := each e he
      have run := inRun_of hs form hp
      obtain ⟨pi, info, ⟨called, moves, entry⟩ | entry⟩ := siteMember_entry eq
      · rw [entry]
        refine ⟨.inl rfl, ?_⟩
        show (c.inRun s.fn p && _) = true
        rw [run]
        simp only [SourceSite.entry, fn, Option.bind_some, info, Option.any_some, called, moves, Option.isNone_none, Bool.and_self]
      · rw [entry]
        refine next_placed ?_ (.inl rfl)
        show (c.inRun s.fn p || _) = true
        rw [run, Bool.true_or]
  · exact loop form

/-- The row of a formed site, at a point that holds what its members are given,
launches it. -/
theorem siteRow_launched (formed : SitesFormed c) {s : SourceSite} {pt : SourcePt} (site : c.siteAt pt = some s)
    {range : Option (Int × Int)} {refs : List (String × Held)} {inside : Option MemberAt}
    (role : pt.caller = some (.launch range refs inside)) (act : ActId) :
    ∃ ms cells next, siteRow c.base.params c.base.source s pt act = .finish (.overlap ms cells next) := by
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have at_ := List.find?_some site
  obtain ⟨f, fn, _, sound⟩ := formed s hs
  have loop : s.form ≠ .run → (∃ pi, posInfo f s.first = some pi ∧ pi.stmt.prod = "for_stmt" ∧
      (enterWith f.body s.first 0).isSome = true) →
      ∃ ms cells next, siteRow c.base.params c.base.source s pt act = .finish (.overlap ms cells next) := by
    rintro form ⟨pi, info, _, body⟩
    obtain ⟨⟨first, passed⟩, into⟩ := Option.isSome_iff_exists.mp body
    cases range with
    | none =>
      cases kind : s.form with
      | run => exact absurd kind form
      | loop | certified => simp [kind, role] at at_
    | some r =>
      obtain ⟨lower, upper⟩ := r
      cases kind : s.form with
      | run => exact absurd kind form
      | loop | certified =>
        simp only [siteRow, fn, kind, info, into, role]
        exact ⟨_, _, _, rfl⟩
  cases kind : s.form with
  | run =>
    simp only [kind] at sound
    obtain ⟨_, _, entries, last⟩ := sound
    obtain ⟨ms, launch, _⟩ := mapM_ok_each (entries pt.inside act pt.refs)
    have ready : s.ready f pt = true := by
      unfold SourceSite.ready
      rw [role]
    cases final : s.positions.getLast? with
    | none =>
      rw [final] at last
      cases last
    | some p =>
      cases next : followingWith f.body p with
      | none =>
        rw [final, Option.bind_some, next] at last
        cases last
      | some r =>
        simp only [siteRow, fn, kind, ready, launch, final, next, Option.bind_some, Option.map_some, ↓reduceIte]
        exact ⟨_, _, _, rfl⟩
  | loop | certified =>
    simp only [kind] at sound
    exact loop (by rw [kind]; exact nofun) sound

private theorem memberCallRow_ends {pt : SourcePt} (held : c.callHeld pt.fn pt.pos = true) (caller : ActId) :
    RowEnds (Control.Settled c.Placed) RowFine (memberCallRow c.base.params c.base.source pt caller) := by
  have whole := held
  unfold SiteCode.callHeld at held
  have held := (Bool.and_eq_true_iff.mp held).2
  cases info : (c.base.source.fn? pt.fn).bind fun f => posInfo f pt.pos with
  | none =>
    rw [info] at held
    cases held
  | some pi =>
  have held : (callStatement c.base.params c.base.source pi.stmt && (partMove? pi.scope pi.stmt).isNone) = true := by
    rw [info] at held
    exact held
  obtain ⟨statement, moves⟩ := Bool.and_eq_true_iff.mp held
  have moves : partMove? pi.scope pi.stmt = none := by simpa using moves
  unfold callStatement at statement
  obtain ⟨kind, called⟩ := Bool.and_eq_true_iff.mp statement
  obtain ⟨⟨g, args⟩, call⟩ := Option.isSome_iff_exists.mp called
  simp only [memberCallRow, info, kind, moves, call, ↓reduceIte]
  refine ends_callRow (mk := fun q _ => q) (fun q _ none => placed_source none) ?_
  intro r resumed
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resumed
  exact ⟨.inr (memberReturn_returns ..), whole⟩

end RowReasons

open RowReasons in
/-- Each row of a source's code, at a point an execution reaches, gives only
reasons with an owner that the code does not exclude, and goes on at such
points. -/
theorem SiteCode.rowAt_ends {c : SiteCode} (formed : SitesFormed c)
    (texts : ReaderTexts c.base.params c.base.source) {pt : SourcePt} (placed : c.Placed pt)
    (stands : (pt.caller = none ∨ (∃ w, pt.caller = some (.member w)) ∧ pt.phase ≠ memberReturnPhase) →
      ∀ f pi s, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
        (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
          RowStands c.base.params c.base.source f { pt with caller := none } s) (act : ActId) :
    RowEnds (Control.Settled c.Placed) RowFine (Code.rowAt c pt act) := by
  have bare : ∀ ctl : Control SourcePt, (ctl.Settled (Bare c)) → ctl.Settled c.Placed := by
    intro ctl h
    cases ctl with
    | call _ _ _ _ | start _ _ _ _ _ => exact ⟨h.1.placed, h.2.placed⟩
    | overlap _ _ _ => exact ⟨fun e he => (h.1 e he).placed, h.2.placed⟩
    | atomicBegin _ _ _ => exact ⟨h.1, h.2.placed⟩
    | ret _ | endExecution _ _ _ _ => exact True.intro
    | close _ _ _ | input _ _ => exact h.elim
    | _ => exact Bare.placed h
  cases site : c.siteAt pt with
  | some s =>
    show RowEnds _ _ (c.rowAt pt act)
    simp only [SiteCode.rowAt, site]
    exact siteRow_ends formed site placed act
  | none =>
    show RowEnds _ _ (c.rowAt pt act)
    unfold SiteCode.Placed at placed
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role]
      have same : { pt with caller := none } = pt := by rw [← role]
      exact ends_mono bare (plainRow_ends texts role (by simpa only [same] using stands (.inl role)) act)
    | some r =>
      cases r with
      | call a =>
        simp only [role] at placed
        have run := (Bool.and_eq_true_iff.mp placed.2).1
        simp only [SiteCode.rowAt, site, role, run, ↓reduceIte]
        rcases placed.1 with entry | returned
        · simp only [SourcePt.returnsMember, entry, show ((0 : Nat) == memberReturnPhase) = false from rfl,
            show ((0 : Nat) == discardPhase) = false from rfl, Bool.or_self, Bool.and_false, Bool.false_eq_true,
            beq_self_eq_true, ↓reduceIte]
          exact memberCallRow_ends placed.2 a
        · simp only [returned, ↓reduceIte]
          exact .finish _ True.intro
      | member w =>
        simp only [role] at placed
        simp only [SiteCode.rowAt, site, role, placed, ↓reduceIte]
        split
        · exact w.handBack_ends act True.intro
        · rename_i on
          refine w.row_ends act (fun ctl h => control_placed placed act h ?_) (by decide +kernel)
            (plainRow_ends (c := c.marking) (marking_texts texts) rfl (fun f pi s fn info rows =>
              marking_stands (stands (.inr ⟨⟨w, role⟩, by simpa using on⟩) f pi s fn info rows)) act)
          intro e _ _ _ eq
          subst eq
          exact h.1.placed
      | launch _ _ _ =>
        simp only [role] at placed
        rw [site] at placed
        exact absurd placed.1 (by simp)

theorem SiteCode.entry_caller (c : SiteCode) : (Code.entry c : SourcePt).caller = none := by
  show c.base.source.entryPt.caller = none
  unfold Source.entryPt
  split
  · exact entryWith_caller _
  · rfl

theorem SiteCode.entry_placed (c : SiteCode) : c.Placed (Code.entry c) :=
  placed_source c.entry_caller

end Kernel
