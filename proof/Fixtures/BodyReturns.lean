import Fixtures.EntryReturnInstances
import Fixtures.JoinHistories
import Whitefoot.DescribeProof.BodyKept

/-!
# What a caller's store has of the machine at its callee's end

`BodyKept.kept` compares the caller's store after a call with the store when
the callee's last row has run: at every root the caller's strand can read, with
the destinations the row left empty emptied. The programs here are run, and at
each call of `main` the check builds the caller's store as `ReturnsKeepStore`
gives it: the store of the caller's row with the places of the call's row
(`callPlaces`) taken from the callee's end.

An in-place update that moves its target passes the value to the callee and
leaves the target empty until the return [OP-12]. The state gives the target
its old value until its own write. So neither what the state reads
(`Untouched`) nor the places of a parameter that no clause reads through are
the same in the two stores, and `kept` and the reads of the clauses are.

A joined call is checked for what `JoinKept` adds to `StoreKept`, and for what
`JoinsReachTheirStarts` says of its start.

The result has the name and the type the callee declares (`BodyKept.named`,
`JoinKept.named`). A result of another name or type is refused by that alone:
`StoreKept` and the other fields hold of it where no clause reads the result.
-/

namespace BodyReturns

open Kernel Fixture DeclaredPlaces StatementInstances

section Checks

variable {σ : StateSetting}

/-- `KeptRoot`, decided. -/
def keptRootB (s : StrandId) (held : List ObjId) (act : ActId) : Root → Bool
  | .binding a _ => a.1 == s && a != act
  | .constant _ => true
  | .state o => held.contains o
  | _ => false

theorem keptRootB_iff {s : StrandId} {held : List ObjId} {act : ActId} {r : Root} :
    keptRootB s held act r = true ↔ KeptRoot s held act r := by
  unfold KeptRoot StrandLocal.Readable
  cases r <;> simp [keptRootB]

/-- `StrandLocal.SameOn` at the roots of `KeptRoot`, decided at the roots and
the activations the two stores have. -/
def keptB (s : StrandId) (held : List ObjId) (act : ActId) (t u : Store) : Bool :=
  ((t.roots ++ u.roots).all fun x => !keptRootB s held act x.1 || sameHeld (u.root? x.1) (t.root? x.1)) &&
    (t.acts ++ u.acts).all fun a => !(a.1 == s && a != act) || t.acts.contains a == u.acts.contains a

theorem root?_none {t : Store} {r : Root} (h : ∀ x ∈ t.roots, x.1 ≠ r) : t.root? r = none := by
  unfold Store.root?
  rw [List.find?_eq_none.mpr fun x hx => by simpa using h x hx]
  rfl

theorem keptB_sound {s : StrandId} {held : List ObjId} {act : ActId} {t u : Store} (h : keptB s held act t u = true) :
    StrandLocal.SameOn (KeptRoot s held act) t u := by
  obtain ⟨roots, acts⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun r hr => ?_, fun a n hn => ?_⟩
  · by_cases there : ∃ x ∈ t.roots ++ u.roots, x.1 = r
    · obtain ⟨x, hx, rfl⟩ := there
      have one := List.all_eq_true.mp roots x hx
      rw [keptRootB_iff.mpr hr, Bool.not_true, Bool.false_or] at one
      exact sameHeld_eq one
    · have none_ : ∀ x ∈ t.roots ++ u.roots, x.1 ≠ r := fun x hx eq => there ⟨x, hx, eq⟩
      rw [root?_none fun x hx => none_ x (List.mem_append_right _ hx),
        root?_none fun x hx => none_ x (List.mem_append_left _ hx)]
  · have kept : (a.1 == s && a != act) = true := keptRootB_iff.mpr hn
    by_cases there : a ∈ t.acts ++ u.acts
    · have one := List.all_eq_true.mp acts a there
      rw [kept, Bool.not_true, Bool.false_or, beq_iff_eq, Bool.eq_iff_iff, List.contains_iff_mem,
        List.contains_iff_mem] at one
      exact one.symm
    · rw [List.mem_append] at there
      exact ⟨fun mem => absurd (.inr mem) there, fun mem => absurd (.inl mem) there⟩

/-- `CallInfo.readsThrough`, decided. -/
def readsThroughB (info : CallInfo σ) (x : String) : Bool :=
  info.returnClauses.any fun c => c.1.readUses.any fun u =>
    u.root == x && (u.selection.isSome && info.capturedCount u == false)

theorem readsThroughB_iff {info : CallInfo σ} {x : String} : readsThroughB info x = true ↔ info.readsThrough x := by
  unfold readsThroughB CallInfo.readsThrough
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists]

/-- Whether two stores hold the same where the references `held` lead. -/
def leadAlike (held : List Held) (t u : Store) : Bool :=
  held.all fun h => (heldPlaces h).all fun p => sameHeld (t.get? p) (u.get? p)

/-- `BodyKept.named` and `JoinKept.named`, decided. -/
def namedB (info : CallInfo σ) (result : RootEntry σ.toRelSetting) : Bool :=
  result.name == info.contract.result && σ.sameTy result.ty info.resultTy

/-- `StoreKept.call`, decided where its clauses read names alone: a clause that
reads a name the frame of the return does not have leaves its premise false,
and else `CallReturned` holds. -/
def callB (st : State σ) (info : CallInfo σ) (v : SValuation) (a a' : ArrivalAt σ)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting) : Bool :=
  (info.returnClauses.any fun c => c.1.readUses.any fun u => u.selection.isNone &&
      !readHolds σ.toRelSetting (returnFrame σ params result a.store a'.store a'.history) (.name u.root)) ||
    EntryReturnInstances.returnedB st info v a a' params result

/-- The frame's entries of the parameters of a call that activation `act` of the
callee runs, each with what its argument evaluates to. -/
def paramsOf (st : State σ) (info : CallInfo σ) (v : SValuation) (act : ActId) : List (RootEntry σ.toRelSetting) :=
  info.ctx.params.filterMap fun (x, ty) =>
    (((info.values.lookup x).or (info.refs.lookup x)).bind fun y => contentIn (evalAll σ v st) (st.canon y)).map
      fun held => { name := x, root := .binding act x, held, ty }

/-- Whether an act changes no store. -/
def readsOnly : Act σ → Bool
  | .write .. | .through .. | .declare .. | .atomic .. | .leave .. => false
  | _ => true

end Checks

/-! ## The calls of a run -/

/-- What is seen of a call that ran a body.

- `empty`: the destinations the caller's row left empty (`Control.vacated`).
- `retained`: at those destinations outside the row the caller's arrival
  still holds its old value, until the result is assigned.
- `slots`: the hidden slots of the caller that hold a value when the callee ends.
- `settled`: what the caller's state reads is untouched between the two stores.
- `reads`: the two stores hold the same where each reference parameter leads,
  and `through` where those lead that a clause reads through, `clauses` being
  their names.
- `kept`: `BodyKept.kept`.
- `stored`: `StoreKept.call`, by `callB`, which refuses a clause that reads
  through a reference.
- `named`: `BodyKept.named`. -/
structure Seen where
  pos : SPos
  empty : List Place
  retained : Bool
  slots : List String
  clauses : List String
  settled : Bool
  reads : Bool
  through : Bool
  kept : Bool
  stored : Bool := true
  named : Bool := true
  deriving BEq, Repr

/-- The callee's end of a call that activation `act` made at the first of these
carries: the first machine at which a frame directly above it returns. -/
def calleeEnd (code : SourceCode) (act : ActId) (ks : List FactsCarry) : Option (Frame SourcePt × List Owned × Machine SourcePt) :=
  ks.findSome? fun k => do
    let strand ← k.prev.strand? []
    let h :: below :: _ := strand.frames | none
    guard (below.act == act && strand.pending.isEmpty)
    match execRow strand.reach (Code.rowAt code h.point h.act) k.prev.store [] with
    | .ok store events (.ret rs) => some (h, rs, k.prev.afterRow [] store events)
    | _ => none

/-- What is compared at each call of a body in the first strand of a run.
`after` changes the caller's store after the call, `emptied` the places the
row left empty, `rename` the result's name, and `retype` gives the result the
type `Bool`. -/
def seen (text : String) (after : ActId → Store → Store := fun _ s => s)
    (emptied : List Place → List Place := id) (rename : String → String := id) (retype : Bool := false) : List Seen :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := sourceStateSettingOf (typeDeclsOf tree)
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    let F : FactsSpec σ :=
      { src := readSource tree, sym := symOf tree, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    let ks := RowActsInstances.Destructuring.carried code F
    let read := fun (k : FactsCarry) (g : Frame SourcePt) => arrivalRead σ F.hist F.referent (some k.records) [] g k.prev
    let valued := fun (k : FactsCarry) (g : Frame SourcePt) =>
      witnessValuation F.src (read k g) g.act g.point ((k.wits.lookup g.act).getD { last := g.point })
    ks.zipIdx.filterMap fun (k, i) => do
      let g ← atPoint k.prev
      let strand ← k.prev.strand? []
      let .ok store _ (.call entry passed dests resume) :=
        execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] | none
      let later := ks.drop (i + 1)
      let (h, rs, atEnd) ← calleeEnd code g.act later
      -- The caller's next arrival, whose valuation names what the call gives.
      let (next, f) ← later.findSome? fun k' => do
        let f ← atPoint k'.prev
        guard (f.act == g.act)
        return (k', f)
      let .continuation _ before info _ := SymCode.into F.sym
          ((List.range 6).foldl (fun q _ => match SymCode.into F.sym q with
            | .step r _ => if r.tag == "" then q else r
            | _ => q) (SPt.of f.point)) | none
      guard (before.all readsOnly)
      let st0 ← stateAt F.sym F.derives (SPt.of g.point)
      let a := read k g
      let (a1, v1) ← takeActs (valued next f) st0 before a (valued k g)
      let st := st0.applyAll before
      let writes := (callPlaces σ st info v1 a1.store).map (·.2)
      let taken ← writes.foldlM (fun s p => s.put p (atEnd.store.get? p)) a1.store
      let s2 := after g.act taken
      let a2 := { a1 with store := s2 }
      let v2 := placed ((renewed st v1 (valued next f)).supply [(info.result, some (.owned (packResults rs)))]) a2
      let empty := (Control.call entry passed dests resume).vacated store
      let refs := info.refs.map (·.1)
      let through := refs.filter (readsThroughB info)
      let result : RootEntry σ.toRelSetting :=
        { name := rename info.contract.result, root := .binding h.act info.contract.result,
          held := .owned (packResults rs), ty := if retype then σ.truth else info.resultTy }
      let held := fun (names : List String) => (passed.filter fun b => names.contains b.1).map (·.2)
      return {
        pos := g.point.pos, empty
        retained := empty.all fun d => writes.any (·.overlaps d) || sameHeld (s2.get? d) (a1.store.get? d)
        slots := (s2.activationRoots g.act).filterMap fun
          | .binding _ x => if x.startsWith "#" then some x else none
          | _ => none
        clauses := through
        settled := untouchedB σ (callContinuation σ st info) v2 a2 { a2 with store := atEnd.store }
        reads := leadAlike (held refs) s2 atEnd.store
        through := leadAlike (held through) s2 atEnd.store
        kept := keptB [] strand.holding h.act atEnd.store (s2.emptied (emptied empty))
        stored := callB st info v1 a1 a2 (paramsOf st info v1 h.act) result
        named := namedB info result }

def tokenDecl := "nocopy struct Token {\n  number: u64;\n  mark: u64;\n}\n\n" ++
  "fn bump(old: Token) -> made: Token pure {\n  let Token(number: n, mark: m) = move old;\n" ++
  "  return Token(number: m, mark: n);\n}\n\n"

def holderDecl := tokenDecl ++ "nocopy struct Holder {\n  count: u64;\n  token: Token;\n}\n\n" ++
  "fn swap(old: Token, r: &Holder, q: &u64) -> made: Token reads(r.count), reads(q) contract {\n" ++
  "  requires q^ == 7_u64;\n  ensures q^ == 7_u64;\n} {\n  let c = r^.count;\n" ++
  "  let Token(number: n, mark: m) = move old;\n  return Token(number: n, mark: c);\n}\n\n"

def other : String → Root := fun x => .binding ([], 0) x

/-! ### `set x = f(move x)` -/

def moved : String := program tokenDecl ["  let k = 1_u64;", "  let t = Token(number: 1_u64, mark: 2_u64);",
  "  set t = bump(old: move t);", "  let Token(number: n, mark: m) = move t;"]

#eval StartedArguments.expect "the run of `moved`" (problems "moved" moved) []
#eval StartedArguments.expect "`moved`" (seen moved) [
  { pos := [2], empty := [⟨other (binderName "t" [1]), []⟩], slots := [], clauses := [], settled := false, reads := true,
    through := true, kept := true, retained := true }]

/-! ### `set x.f = g(move x.f, r)`, where `r` refers to `x`

`swap` reads `r^.count` alone, so the consumption of `x.f` is apart from what
it reads [EFF-5]. The part of `r^` that the update took is empty while `swap`
runs. -/

def movedField : String := program holderDecl ["  let k = 7_u64;",
  "  let made = Token(number: 1_u64, mark: 2_u64);", "  let p = Holder(count: 8_u64, token: move made);",
  "  set p.token = swap(old: move p.token, r: &p, q: &k);", "  let n = p.count;"]

#eval StartedArguments.expect "`movedField`" (seen movedField) [
  { pos := [3], empty := [⟨other (binderName "p" [2]), [1]⟩], slots := [], clauses := ["q"], settled := false,
    reads := false, through := true, kept := true, retained := true, stored := false }]

/-! ### A copied target, and one behind a reference -/

def copied : String := program ("fn next(old: u64) -> made: u64 pure {\n  return old +wrap 1_u64;\n}\n\n" ++
    "fn step(r: &u64) -> made: u64 reads(r) {\n  return r^ +wrap 1_u64;\n}\n\n")
  ["  let x = 1_u64;", "  let k = 5_u64;", "  set x = next(old: x);", "  set x = step(r: &x);"]

#eval StartedArguments.expect "the run of `copied`" (problems "copied" copied) []
#eval StartedArguments.expect "`copied`" ((seen copied).map fun s => (s.pos, s.empty, s.settled, s.reads, s.kept)) [
  ([2], [], true, true, true), ([3], [⟨other (hiddenName "result" [3]), []⟩], true, true, true)]

/-! ### A caller with a value in a hidden slot -/

/-- The bounds of the loop wait in slots of `main` while its body calls. -/
def looped : String := program tokenDecl ["  let t = Token(number: 1_u64, mark: 2_u64);",
  "  for (i in 0_u64..2_u64) {", "    set t = bump(old: move t);", "  }", "  let n = t.mark;"]

def upper : String := hiddenName "upper" [1]

#eval StartedArguments.expect "the run of `looped`" (problems "looped" looped) []
#eval StartedArguments.expect "`looped`" ((seen looped).map fun s => (s.pos, s.slots.contains upper, s.settled, s.kept)) [
  ([1, 0, 0], true, false, true), ([1, 0, 0], true, false, true)]

/-! ### What the comparison refuses -/

/-- Another value at a root of the caller that has one. -/
def altered (x : String) (act : ActId) (s : Store) : Store :=
  match s.root? (.binding act x) with
  | some _ => s.setRoot (.binding act x) (some (.owned (.int 64 false 99)))
  | none => s

-- A place that is no target of the call.
#eval StartedArguments.expect "another value beside the target"
  ((seen moved (after := altered (binderName "k" [0]))).map (·.kept)) [false]
-- A value in a hidden slot.
#eval StartedArguments.expect "another value in a hidden slot"
  ((seen looped (after := altered upper)).map (·.kept)) [false, false]
-- A target the row did not empty.
#eval StartedArguments.expect "another value at a target that was copied"
  ((seen copied (after := altered (binderName "x" [0]))).map (·.kept)) [false, false]
-- The emptied target, compared as it was before the call.
#eval StartedArguments.expect "the emptied target left filled"
  ([moved, movedField].map fun t => (seen t (emptied := fun _ => [])).map (·.kept)) [[false], [false]]

-- Another name or another type of the result, which no clause of `bump` reads.
#eval StartedArguments.expect "a result of another name"
  ((seen moved (rename := (· ++ "_"))).map fun s => (s.kept, s.stored, s.named)) [(true, true, false)]
#eval StartedArguments.expect "a result of another type"
  ((seen moved (retype := true)).map fun s => (s.kept, s.stored, s.named)) [(true, true, false)]

-- Emptying the arrival too soon is invisible to `kept`, which empties it
-- again. The comparison outside the call's writes catches it.
#eval StartedArguments.expect "the arrival lost the moved value before assignment"
  ((seen moved (after := fun act s => s.setRoot (.binding act (binderName "t" [1])) none)).map
    fun r => (r.kept, r.retained)) [(true, false)]

/-! ## A joined call -/

/-- What is seen of the join of a started call that a binding takes.

- `kept`: the direct `CallReturned` check, including every clause read.
- `stored`: the implication in `StoreKept.call`.
- `onlyResultMissing`: a clause reads the missing declared result and all
  other reads succeed, including at least one argument read.
- `child`, `alone`, `into`, `returned`: what `JoinKept` adds: the strand waited
  for is a child of the caller's frame, it returned from its only frame, its
  result goes to the join's destination, and the result is what it returned.
- `taken`: the caller's binding holds that value at its next arrival.
- `made`: a row of the caller made the strand.
- `reach`: every row after the start is in its reach (`Reader.InReach`).
- `named`: the start and the join have one callee and one list of values and
  of references.
- `argued`: at the join the names of the arguments stand for what the start gave.
- `declared`: the result has the name and the type the callee declares
  (`JoinKept.named`). -/
structure Joined where
  kept : Bool
  child : Bool
  alone : Bool
  into : Bool
  returned : Bool
  taken : Bool
  made : Bool
  reach : Bool
  named : Bool
  argued : Bool
  declared : Bool
  stored : Bool
  onlyResultMissing : Bool
  deriving BEq, Repr

def Joined.all : Joined := ⟨true, true, true, true, true, true, true, true, true, true, true, true, false⟩

/-- The joins of a run's first strand, each result as `value` changes it,
`rename` its name, and `retype`, which gives it the type `Bool`. -/
def joins (text : String) (value : Owned → Owned := id) (rename : String → String := id) (retype : Bool := false) :
    List Joined :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := sourceStateSettingOf (typeDeclsOf tree)
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    let F : FactsSpec σ :=
      { src := readSource tree, sym := symOf tree, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    let ks := RowActsInstances.Destructuring.carried code F
    let rowOf := fun (k : FactsCarry) (s : StrandId) => do
      let g ← (readyOf k.prev).lookup s
      let strand ← k.prev.strand? s
      match execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] with
      | .ok store events c => some (g, strand, store, events, c)
      | _ => none
    ks.zipIdx.filterMap fun (k, j) => do
      let (g, _, _, _, .joinOne dest _) ← rowOf k [] | none
      let after ← ks[j + 1]?
      guard ((k.prev.strand? []).map (·.steps) != (after.prev.strand? []).map (·.steps))
      let t ← g.children.find? fun i => (k.prev.strand? i).any fun x => x.resultTo == some dest
      let (under, under_, atEnd, rs) ← ks.findSome? fun n => do
        let (_, under, store, events, .ret rs) ← rowOf n t | none
        let [one] := under.frames | none
        return (under, one, n.prev.afterRow t store events, rs)
      let (g0, args, i) ← ks.zipIdx.findSome? fun (n, i) => do
        let (g0, _, _, _, .start _ args (some _) _ _) ← rowOf n [] | none
        let n' ← ks[i + 1]?
        guard ((n.prev.strand? t).isNone && (n'.prev.strand? t).isSome)
        return (g0, args, i)
      let (_, _, info0) ← F.sym.starts.find? (·.1 == SPt.of g0.point)
      let next ← (ks.drop (j + 1)).find? fun k' => (StartedArguments.ready k'.prev).isSome
      let f ← StartedArguments.ready next.prev
      let .continuation _ before info _ := SymCode.into F.sym
          ((List.range 6).foldl (fun q _ => match SymCode.into F.sym q with
            | .step r _ => if r.tag == "" then q else r
            | _ => q) (SPt.of f.point)) | none
      guard before.isEmpty
      let st ← stateAt F.sym F.derives (SPt.of g.point)
      let a := arrivalRead σ F.hist F.referent (some k.records) [] g k.prev
      let v := witnessValuation F.src a g.act g.point ((k.wits.lookup g.act).getD { last := g.point })
      let params := paramsOf st info v under_.act
      let result : RootEntry σ.toRelSetting :=
        { name := rename info.contract.result, root := .binding g.act info.contract.result,
          held := .owned (value (packResults rs)), ty := if retype then σ.truth else info.resultTy }
      let frame := returnFrame σ params result a.store a.store a.history
      let uses := info.returnClauses.flatMap fun c => c.1.readUses
      let others := uses.filter fun u => u.root != info.contract.result
      return {
        kept := EntryReturnInstances.returnedB st info v a a params result
        stored := callB st info v a a params result
        onlyResultMissing := (uses.any fun u => u.root == info.contract.result && u.selection.isNone) &&
          !readHolds σ.toRelSetting frame (.name info.contract.result) &&
          (others.any fun u => params.any fun p => p.name == u.root) &&
          EntryReturnInstances.namesRead (σ := σ) frame others
        child := g.children.contains t
        alone := under.frames.length == 1
        into := under.resultTo == some dest
        returned := sameHeld (some result.held) (some (.owned (packResults rs)))
        taken := sameHeld (next.prev.store.get? dest) (some (.owned (packResults rs))) &&
          atEnd.store.roots.length != 0
        made := i < j
        reach := ((ks.drop (i + 1)).take (j - i)).all fun n => (StartedArguments.ready n.prev).all fun x =>
          x.act != g.act || Reader.startReach (SPt.of g0.point) (SPt.of x.point)
        named := info0.callee == info.callee && info0.values == info.values && info0.refs == info.refs
        argued := StartedArguments.argumentsKept st v info.values args
        declared := namedB info result }

-- The argument is assigned before the join; the two starts are joined in another order.
#eval StartedArguments.expect "the join of `assigned`" (joins StartedArguments.assigned) [.all]
#eval StartedArguments.expect "the joins of `bound`" (joins JoinHistories.bound) [.all, .all]
#eval StartedArguments.expect "the joins of `rounds`" ((joins StartedArguments.rounds).map (·.reach)) [true, true]
-- Another value than the one returned: `StoreKept` does not tell it, and `JoinKept` does.
#eval StartedArguments.expect "the join of `assigned`, another result"
  (joins StartedArguments.assigned (value := fun _ => .int 8 false 9)) [{ Joined.all with returned := false }]
-- Renaming the result makes only `out` unreadable in `out == x`. The premise
-- of `StoreKept.call` fails, while `JoinKept.named` rejects the new name.
#eval StartedArguments.expect "the join of `assigned`, a result of another name"
  (joins StartedArguments.assigned (rename := (· ++ "_")))
  [{ Joined.all with kept := false, onlyResultMissing := true, declared := false }]
#eval StartedArguments.expect "the join of `assigned`, a result of another type"
  (joins StartedArguments.assigned (retype := true)) [{ Joined.all with declared := false }]

end BodyReturns
