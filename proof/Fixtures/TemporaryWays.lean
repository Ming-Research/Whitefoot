import Fixtures.EndedTemporaries

/-!
# What leads to a reference no binding holds

An exchange `swap(op, r^)` forms a reference from `r`, writes `op` and then writes through
the one it formed, which no binding holds. `TemporaryResolves` asks at that write that the
reference selects its target still, and that steps of types lead to its place from one it
is taken from (`rootSpots`).

Here `r` has the target a loop's header saves for it: somewhere below `op`. It refers to
the second field of the variant `op` holds. A value of another variant, which has no such
field and storage where it was, leaves such a target selected (`selectsB`), since the place
is below `op` still and there. Only the steps find that no part of `op` is there now
(`unledB_sound`). Where `op` keeps its variant or is not written, the write is taken.

No accepted program writes so: the two places of an exchange are one or apart [OP-11], and
no callee writes a prefix of the target of an update in place [OP-12].
-/

namespace TemporaryWays

open Kernel RelProbe StateProbe StateCounter StatementInstances

instance : DecidableEq cx.Ty := inferInstanceAs (DecidableEq T)

theorem steps_fields (ty : cx.Ty) (f : String) (i : Nat) (el : cx.Ty) (h : cx.field ty f = some (i, el)) :
    (.field f, el) ∈ cx.partSteps ty := by
  have listed : ∀ (ty : T) (f : String) (i : Nat) (el : T), tField ty f = some (i, el) →
      (SStep.field f, el) ∈ tPartSteps ty := by
    intro ty f i el h
    unfold tField at h
    split at h <;> cases h <;> decide
  exact listed ty f i el h

theorem steps_payloads (ty : cx.Ty) (vn f : String) (i : Nat) (el : cx.Ty)
    (h : cx.payloadField ty vn f = some (i, el)) : (.payload vn f, el) ∈ cx.partSteps ty := by
  have listed : ∀ (ty : T) (vn f : String) (i : Nat) (el : T), tPayloadField ty vn f = some (i, el) →
      (SStep.payload vn f, el) ∈ tPartSteps ty := by
    intro ty vn f i el h
    unfold tPayloadField at h
    split at h <;> cases h <;> decide
  exact listed ty vn f i el h

/-- Whether a reference that no binding holds, with a content and a type, does not resolve
as `TemporaryResolves` asks. -/
def unledB (st : Cx) (v : SValuation) (a : ArrivalAt cx) (ref : String) : Bool :=
  (contentIn (evalAll cx v st) (st.canon ref)).isSome && ((st.tyOf (st.canon ref)).bind cx.referent).isSome &&
    !resolvesB st v a ref

theorem unledB_sound {st : Cx} {v : SValuation} {a : ArrivalAt cx} {ref : String} (no : unledB st v a ref = true) :
    ¬ TemporaryResolves cx st v a ref := by
  intro holds
  simp only [unledB, Bool.and_eq_true, Bool.not_eq_true'] at no
  obtain ⟨⟨content, type⟩, no⟩ := no
  obtain ⟨h, content⟩ := Option.isSome_iff_exists.1 content
  obtain ⟨ty, type⟩ := Option.isSome_iff_exists.1 type
  obtain ⟨t, type, referent⟩ := Option.bind_eq_some_iff.1 type
  rw [resolvesB_complete steps_fields steps_payloads holds content type referent] at no
  cases no

/-- The place of the second field of what `op` holds. -/
def second : Place := (pl "op").below [1]

/-- A `Jump`, with storage beside its one field. -/
def idle : Owned := .agg false 0 (Parts.ofList [some (u 5), some (u 6)])

/-- `op` holds a `Branch`, and `r` a reference a loop's header saved, below `op`. With
`length` the header says that it is a length of selected entries, and with `lengths` that
one may lie under the cover. -/
def startWith (length : Bool) (lengths : Bool := false) : Cx :=
  let loc : HeaderLoc := { root := "op", steps := [], cover := true }
  let saved : RefTarget := { cond := [], root := "op", ver := "op0", path := [], capture := .saved loc, choice := some "pick" }
  let saved := { saved with entriesLength := length, lengths }
  let st := ({} : Cx).applyAll [.lit "b" (branch 1 2) T.insn, .declare "op" "op" "b" "op0", .lit "other" (branch 3 4) T.insn,
      .lit "idle" idle T.insn, .lit "w" (u 9) u64]
  let st := st.addNode "pick" (.val .own) (T.ref u64)
  (st.addNode "h" (.val (.summary [saved])) (T.ref u64)).perform
    (.declare "r" "r" "h" "r0")

def start : Cx := startWith false

def entered : ArrivalAt cx :=
  let s := storeOf [("op", .owned (branch 1 2)), ("r", .ref second)]
  { store := s, entry := s, history := ([rootOf "op", rootOf "r"] : List Root), took := fun _ => none, place := fun x => some (pl x) }

def values : SValuation := val entered [] [("pick", .ref second), ("h", .ref second)]

/-- A reference in `r` is a place another may be taken from, but for one to a length of
selected entries: no step leads on from it. One that may be a length is no such place for
a target that a write goes through, and is one for a target that may be a length too. -/
def spots (length lengths target : Bool) : List Place :=
  (rootSpots cx (startWith length lengths) values entered
    { cond := [], root := "op", ver := "op0", path := [], lengths := target }).map (·.1)

#guard spots false false false == [pl "op", second]
#guard spots true false false == [pl "op"]
#guard spots false true false == [pl "op"]
#guard spots false true true == [pl "op", second]

/-- What a write of `op` leaves of the history: `r` has ended. -/
def recorded : HistoryOf cx := fun act _ _ (t : List Root) =>
  match act with
  | .write "op" _ _ _ => (t.filter fun x => decide (x ≠ rootOf "r") : List Root)
  | _ => t

/-- A reference formed from the one `r` holds, and `op` written, where a value is given. -/
def before (written : Option String) : List (Act cx) :=
  .refPart "tmp" "h" [] (T.ref u64) :: written.toList.map fun x => .write "op" [] (.value x) "op1"

/-- After those acts: whether the reference selects its target, whether steps lead to its
place, and whether the write through it is taken. None where an act before it is not. -/
def judged (written : Option String) : Option (Bool × Bool × Bool) :=
  (takeActsWith recorded values start (before written) entered values).map fun (a, v) =>
    let st := start.applyAll (before written)
    (selectsB st v a.store "tmp", !unledB st v a "tmp",
      (takeActsWith recorded values start (before written ++ [.through "tmp" [] (.value "w") "op2"]) entered values).isSome)

/-- Fails the build, with what is found, unless it is as expected. -/
def expect (what : String) (found expected : Option (Bool × Bool × Bool)) : IO Unit :=
  if found == expected then pure () else throw (IO.userError s!"{what}: {repr found}")

#eval expect "op is not written" (judged none) (some (true, true, true))
#eval expect "op has another value of its variant" (judged (some "other")) (some (true, true, true))
#eval expect "op has another variant" (judged (some "idle")) (some (true, false, false))

end TemporaryWays
