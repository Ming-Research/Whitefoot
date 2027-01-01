module

public import Whitefoot.Realize
public import Whitefoot.OpTable
public import Whitefoot.Rows
public import Whitefoot.Concurrency
public import Whitefoot.MemberRows
public import Whitefoot.ArrayRows

/-!
# The part that excludes each stuck reason (part L14)

SAFE-1 says that no strand of an accepted program is stuck. The machine
gives a reason for each step that is not defined, and each reason is a
condition some chapter's judgments decide before the program is accepted.
`stuckOwner` names that chapter for each reason the interpreter, the rows of
the construct table and what they call can give; a reason it does not name
belongs to no part, so a proof of SAFE-1 has nothing to exclude it with. The
texts are read out of those files and compared with the table by
`Fixtures/StuckOwners.lean`.
-/

@[expose] public section


namespace Kernel

/-- The chapters whose judgments exclude a stuck reason. -/
inductive StopOwner where
  /-- Chapters 3, 4 and 5: the row reads a tree the grammar derives and names
  the resolver gives [GRAM-2 to GRAM-13, MOD rules] (parts L2 and L13). -/
  | form
  /-- Chapter 6: an operand, a condition, a literal or a construction has its
  declared type [TYPE rules] (part L3). -/
  | typing
  /-- Chapter 7: the place a step reads, consumes, writes, claims or
  releases exists, holds a value and admits the access, each handle ends once,
  and nothing whose release does work is left behind [OWN-1, OWN-2, REF-2,
  STOR-3, LIV-1] (part L4). -/
  | ownership
  /-- Chapters 8 and 11: an operation's domain or the bounds of a subscript or
  of a run hold [OP-17, OP-4, REF-4] (parts L5, L8 and L9). -/
  | operations
  /-- Chapter 9: the reasons `L6Stuck` lists (part L6). -/
  | calls
  /-- Chapter 12: contexts, joins, overlap sites and atomic statements
  [WAIT-2, WAIT-3, PAR-1, PAR-2, SHARE-2] (part L12). -/
  | contexts
  /-- The rows of the model give no step here yet although the document
  defines one, so no chapter excludes the reason and accepted programs reach
  it: the row is still to be written. A reason that a tree no judgment
  accepts and a form the document admits both give is here, since the text
  does not tell them apart. `stopTable` names the item that owes each. -/
  | unmodeled
  /-- No chapter: the guard of an atomic statement called a function that
  returned false, and the statement waits [SHARE-3, WAIT-2]. An execution then
  takes the evaluation back (`GuardRetry.lean`), so no strand of one is stuck
  here. -/
  | falseGuard
  deriving DecidableEq, Repr

/-- The text of a reason: fixed, or fixed but for the name between a prefix
and a suffix. -/
inductive ReasonText where
  | exact (text : String)
  | around (before after : String)
  deriving DecidableEq, Repr

def ReasonText.matches (why : String) : ReasonText → Bool
  | .exact t => why == t
  | .around b a => b.toList.isPrefixOf why.toList && a.toList.isSuffixOf why.toList

/-- The reasons of each part but chapter 9's, whose list is `l6Reasons`. -/
def stopTable : List (StopOwner × List ReasonText) :=
  [(.ownership,
    [.exact whyTailRelease, .exact whyReturnReleaseWork, .exact whyResultReleaseWork,
     .exact whyReturnRef, .exact whyWriteUndefined,
     .exact "a read of a place that does not exist, holds no value or does not admit it",
     .exact "a consumption of a place that does not exist, holds no value or does not admit it",
     .exact "a claim of a place that names no part",
     .exact "a claim of a place that does not exist, holds no value or does not admit it",
     .exact "a guard reads a place that does not exist, holds no value or does not admit it",
     .exact "a release of a place whose root does not admit its consumption",
     .exact "a release of a place that holds no value",
     .exact "a share of an object every handle of which has ended",
     .exact "a share of no object",
     .exact "the end of a handle of no object",
     .exact "the end of a handle of an object that has none",
     .exact "the end of life of no object",
     .exact "a second end of life of an object",
     .exact "the end of life of an object whose creation gave no walk",
     .exact "the end of life of an object whose root holds no value",
     .exact "a close whose place does not exist",
     .exact "a close whose place names no part",
     .exact "a close whose place does not admit the state's write",
     .exact "a close of a place that holds no handle"]),
   (.contexts,
    [.exact whyMemberHost, .exact whyReturnUnjoined, .exact whyTailUnjoined,
     .exact "a member's copy holds no value",
     .exact "a reduced cell that holds no value",
     .exact "a joined context of a binding statement left no result",
     .exact "a join of a binding that no context this activation started writes",
     .exact "a join point of no binding statement's starting call",
     .exact "a join in a function that starts no whole statement",
     .exact "an atomic statement inside another",
     .exact "an atomic statement on an object every handle of which has ended",
     .exact "an atomic statement on no object",
     .exact "an atomic statement naming two objects that may change more than once",
     .exact "a guard's word read of a place that is no live one-word cell's word",
     .exact "a guard's test reads a one-word cell at the point",
     .exact "a guard that writes, consumes or claims",
     .exact "a strand with no activation",
     .exact "a member entry without its site",
     .exact "no statement at a member's position",
     .exact "a member that moves a part of a binding",
     .exact "a member that the next does not directly follow",
     .exact "a site in no function of the source",
     .exact "a member with no call of a function of the source",
     .exact "a member that is no expression statement",
     .exact whyTailInAtomic,
     -- [WAIT-3] starts only a function that waits and takes values alone, and
     -- every host function that waits takes a reference [PRE-2].
     .exact "a start of a host function"]),
   (.operations,
    [.around "the domain of " "'s row does not hold at its operands",
     .exact "a subscript past the elements of a range reference",
     .exact "a run whose lower endpoint is past its upper one",
     .exact "a run past the elements of the run it is taken of"]),
   (.typing,
    [.exact "an object's value that is a reference",
     .exact "a share of a place that holds no handle",
     .exact "an atomic statement's handle place that holds no handle",
     .exact "a share of a value that is no reference to a handle",
     .exact "a float literal that denotes no float of its format",
     .exact "a capacity that is no u64",
     .exact "a head that is no u64",
     .exact "a referent step of a value that is no reference",
     .exact "a range reference's referent read by a step other than a subscript",
     .exact "a range reference's referent read whole",
     .exact "a run of elements outside a borrow",
     .exact "a length of a value that is no range reference",
     .exact "a length of a place that is no run",
     .exact "a length of a place that selects no entries",
     .exact "a length of a value that is no reference to selected entries",
     .exact "a subscript offset that is no u64",
     .exact "a map subscript needs a map and a byte range",
     .exact "a key element must be a byte",
     .exact "a key element must be owned",
     .exact "entries selected outside a borrow",
     .exact "an entries selection needs two places",
     .exact "the selector must name a key set",
     .exact "the selecting key set is malformed",
     .exact "a run endpoint that is no u64",
     .exact "a construction that does not write each declared field",
     .exact "the exchange takes two references",
     .exact "a guard that is no Bool",
     .exact "an object's creation or share in a guard",
     .exact "a condition that is no Bool",
     .exact "a scrutinee that is a reference its expression does not form",
     .exact "a starting call's argument that is a reference",
     .exact "an object's creation or share with other than one argument",
     .exact "a result list of another length",
     .exact "a result list that is a reference",
     .exact "a return of another number of values than its function declares",
     .exact "a construction holding a reference waits for part L4",
     .exact "a destructuring whose type resolves to no struct",
     .exact "a counted loop endpoint that is no u64",
     .exact "a counted loop binder that is no u64",
     .exact "array_filled's value is not of its element type",
     .exact "an argument whose value is not of its parameter's mode",
     .exact "a call whose arguments are not one for each parameter",
     .exact "the end of the execution by a call without one status",
     .exact "an operation on a reference",
     .around "no row of " " takes these operands"]),
   (.form,
    [.exact "an integer literal with no integer suffix",
     .exact "a token that is no literal",
     .exact "an atom nested deeper than its tokens",
     .exact "an atom of no form",
     .exact "a place nested deeper than its tokens",
     .exact "a place step of no form",
     .exact "an expression of no form",
     .exact "a result list bound from no call",
     .exact "the results of no call",
     .exact "a destructuring of no place",
     .exact "a value form with no condition",
     .exact "a binding with no expression",
     .exact "a propagation with no expression",
     .exact "a binding of no form",
     .exact "a conditional with no condition",
     .exact "an assignment with no target",
     .exact "an assignment with no right side",
     .exact "an expression statement with no call",
     .exact "a delivery outside a value initializer",
     .exact "a delivery with no expression",
     .exact "a match with no scrutinee",
     .exact "a counted loop without two endpoints",
     .exact "a counted loop without a binding",
     .exact MemberAt.whyTail,
     .exact "a break outside its loop",
     .exact "a continue outside its loop",
     .exact "an atomic statement whose block goes nowhere",
     .exact "an atomic statement that names no handle",
     .exact "no row at this point",
     .exact "a call with no callee",
     .exact "an entry place waits for part L4",
     .exact "a result of no call to release",
     .exact "a result list's stage past its expressions",
     .around "" " is called through its record",
     .around "" " names no row of the operation table",
     .around "no function " ""]),
   (.falseGuard, [.exact whyFalseGuard]),
   (.unmodeled,
    -- What the reader gives (`RowParams`, and a source whose generic functions
    -- are their instances), a measure's read among it, and the place of a
    -- named constant (#762).
    [.exact "a field place waits for part L4",
     .exact "a payload field place waits for part L4",
     .exact "a subscript waits for part L4",
     .exact "a run of a base with no subscript",
     .exact "what is left of a binding a part moves out of waits for part L4",
     .exact "whether an assignment's target holds a value waits for part L4",
     .exact "whether a held result's type has copy waits for part L3",
     .exact "a call statement's results with no release",
     .exact "a call statement's releases of another number of results",
     .exact "whether an atomic statement's handle is read-only waits for part L3",
     .exact "whether the state an atomic statement's handle names settles once waits for part L3",
     -- The machine has no row for a handle that can write a settled state
     -- beside the target. The specification permits such a handle in the
     -- module declaring the state type. No host module function uses one
     -- to write a state beside the target.
     .exact "an atomic statement that may write a settled state beside its target",
     .exact "a generic identity waits for part L3",
     .exact "an arm naming a const waits for part L3",
     .exact "a variant arm waits for part L3",
     .around "a type argument of " " that is no numeric type",
     .around "the name " " is not in scope",
     .exact "array_filled's type arguments are outside the provisional rows",
     .exact "array_filled takes an element type and a count, and one value",
     -- A call in an atomic statement's guard (#2454). The second is also given
     -- where the reader names no instance of the callee (`RowParams.target`).
     .exact "a function call outside a call position",
     .around "no instance of " " at a call position here",
     -- The entry of a definition the build supplies, in a code that links none.
     -- `LinkedCode` enters it; the reader's code does not link (#2452).
     .exact whyUnlinked,
     -- A result list bound from a function with several results and no source
     -- body whose instance the reader does not name (`RowParams.target`, #762). A
     -- starting call there, which WAIT-3 refuses, gives this text too.
     .exact "a result list bound from no function"])]

/-- The part whose judgments exclude a stuck reason, or none for a reason of
no part. -/
def stuckOwner (why : String) : Option StopOwner :=
  if why ∈ l6Reasons then some .calls
  else (stopTable.find? fun x => x.2.any (·.matches why)).map (·.1)

/-- The one reason of no chapter's is a false guard's. -/
theorem falseGuard_reason {why : String} (h : stuckOwner why = some .falseGuard) : why = whyFalseGuard := by
  unfold stuckOwner at h
  split at h
  · cases h
  · obtain ⟨x, hx, owner⟩ := Option.map_eq_some_iff.mp h
    have table : ∀ x ∈ stopTable, x.1 = .falseGuard → x.2 = [.exact whyFalseGuard] := by decide +kernel
    have found := List.find?_some hx
    rw [table x (List.mem_of_find?_eq_some hx) owner] at found
    simpa [ReasonText.matches] using found

/-- The reasons given to chapter 9 are those its own statement
`CallStepsProgress` excludes. -/
theorem l6Stuck_of_owner {why : String} (h : stuckOwner why = some .calls) : L6Stuck why := by
  unfold stuckOwner at h
  split at h
  · assumption
  · exfalso
    obtain ⟨x, hx, ho⟩ := Option.map_eq_some_iff.mp h
    have table : ∀ x ∈ stopTable, x.1 ≠ StopOwner.calls := by
      unfold stopTable
      simp
    exact table x (List.mem_of_find?_eq_some hx) ho

/-- The reasons chapter 9's statement takes as excluded by chapter 7. -/
theorem ownership_owns :
    stuckOwner whyReturnReleaseWork = some .ownership ∧ stuckOwner whyResultReleaseWork = some .ownership ∧
      stuckOwner whyTailRelease = some .ownership ∧ stuckOwner whyWriteUndefined = some .ownership := by
  decide +kernel

/-- The reasons chapter 9's statement takes as excluded by chapter 12. -/
theorem contexts_own :
    stuckOwner whyReturnUnjoined = some .contexts ∧ stuckOwner whyTailUnjoined = some .contexts := by
  decide +kernel

end Kernel
