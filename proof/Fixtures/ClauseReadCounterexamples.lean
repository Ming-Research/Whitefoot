import Whitefoot.InvariantReads
import Fixtures.OwnershipCases
import Fixtures.StateCounterexamples
import Whitefoot.DescribeStatements.ClauseReads

/-!
# What a clause reads that is not there (#2001)

`ClauseReadsAvailable` (`Whitefoot/DescribeStatements.lean`) says that what a
contract or an invariant reads is there where it is judged. The sections show
what its statement needs to say so:

- `AtReturn`: which machine a call ended in, and which root a reference
  parameter is read at. The hypotheses the statement had hold, and the read is
  not available.
- `AfterWrite`: the history of an arrival after a write counts as valid each
  reference the write spares.
- `InBody`: that acceptance judges what an invariant reads. Each program is
  accepted where its body lists nothing of that, and refused where the body
  lists it (`Node.reads`), if the reference has ended [REF-2] or the binding
  was moved [OWN-17]. What a state then lacks is in `StateCounterexamples.ConsumedInvariant` and
  `StateCounterexamples.ConsumedHeader`: the obligations of the invariant are
  derived, and what it reads holds no value.
- `Listing`: the premise that the body lists those reads. It fails of the body
  that lists none, of one that leaves out what a certificate's step reads, and
  of one that lists a read before the ends of scopes it comes after, at a loop's
  header those the loop's body ends. It asks for the reads of a range clause too.
- `Counts`: the premise that a range's count is a `u64`.
-/

namespace ClauseReadCounterexamples

/-! ## At a call's return -/

namespace AtReturn

open Kernel RelProbe StateProbe StateCounter
open StateCounter.ReturnReads.UnselectedRoute (arrPost arrInfo arrHeld arrA arrArg)

/-- What `ReadsThere.returns` took of a return, `n` being the store and the
history of any machine of the execution. -/
structure Took (st : Cx) (info : CallInfo cx) (v : SValuation) (a1 a2 : ArrivalAt cx) (n : ArrivalAt cx)
    (params : List (RootEntry cx.toRelSetting)) (result : RootEntry cx.toRelSetting) : Prop where
  args : ReturnArgs cx st info v params
  resulting : ResultEntry cx info result
  constants : ConstantsKept cx.toRelSetting a1.store a2.store
  history : a2.history = n.history
  held : ∀ e ∈ params, ∀ p ∈ heldPlaces e.held, a2.store.get? p = n.store.get? p
  posts : PostconditionsAtReturn cx info (returnFrame cx params result a1.store a2.store a2.history)

/-- The callee returns a `Jump`, and its postcondition is of a `Branch`. -/
def returned : RootEntry cx.toRelSetting := entryOf "out" T.insn (.owned (jump 4))

/-- The read `q^` the postcondition makes, in the subscript `q^[out.t]`. -/
def referent : ReadUse := ⟨[], "q", .index (deref "q") (.payload (n "out") "Branch" "t"), some false⟩

theorem referent_read : ∃ s tag, (s, tag) ∈ arrInfo.returnClauses ∧ referent ∈ s.readUses :=
  ⟨_, _, (List.mem_cons_self : ((arrPost.atResult "out").1, some "Branch") ∈ arrInfo.returnClauses),
    (List.mem_cons_self : referent ∈ (arrPost.atResult "out").1.readUses)⟩

theorem args (root : Root) :
    ReturnArgs cx arrHeld arrInfo (val arrA []) [{ arrArg with root }] := by
  refine ⟨rfl, by change ["out", "q"].Nodup; decide, ?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨rfl, Or.inr ⟨"rs", T.arr u64, rfl, rfl, rfl, rfl, Or.inl ⟨pl "s", [], rfl⟩⟩⟩

theorem result : ResultEntry cx arrInfo returned := ⟨rfl, rfl, _, rfl, rfl⟩

/-- The route is not the one the result selects, so the postcondition says
nothing, whatever the stores and the history are. -/
theorem posts (params : List (RootEntry cx.toRelSetting)) (before after : Store) (history : cx.History) :
    PostconditionsAtReturn cx arrInfo (returnFrame cx params returned before after history) := by
  intro e he
  have he' : e ∈ [arrPost] := he
  obtain rfl := List.mem_singleton.mp he'
  intro h
  have no : evalRel cx.toRelSetting (returnFrame cx params returned before after history)
      (.isV (n "out") false "Branch") = some false := rfl
  exact absurd (no.symm.trans h) (by decide)

theorem unavailable_of_ended (params : List (RootEntry cx.toRelSetting)) (before after : Store)
    (history : cx.History) (root : Root) (hp : params = [{ arrArg with root }]) (ended : history.contains root = false) :
    ¬ referent.available cx (returnFrame cx params returned before after history) := by
  subst hp
  rintro ⟨e, ty, w, he, valid, _⟩
  have he' : some { arrArg with root } = some e := he
  cases he'
  exact absurd (ended.symm.trans valid) (by decide)

/-- A machine before the referent existed: nothing is stored and no reference
was formed. -/
def earlier : ArrivalAt cx := { arriveCx [] with history := ([] : List Root) }

/-- The return read at a machine before the argument was formed. -/
theorem of_an_earlier_machine :
    Took arrHeld arrInfo (val arrA []) arrA earlier earlier [arrArg] returned ∧
      ¬ referent.available cx (returnFrame cx [arrArg] returned arrA.store earlier.store earlier.history) :=
  ⟨{ args := args (rootOf "rs"), resulting := result
     constants := by
       intro x ty k _
       rfl
     history := rfl
     held := fun _ _ _ _ => rfl
     posts := posts _ _ _ _ },
   unavailable_of_ended _ _ _ _ (rootOf "rs") rfl rfl⟩

/-- The return read at the right machine, with the parameter at a root that
holds no reference. -/
theorem of_another_root :
    Took arrHeld arrInfo (val arrA []) arrA arrA arrA [{ arrArg with root := rootOf "other" }] returned ∧
      ¬ referent.available cx
        (returnFrame cx [{ arrArg with root := rootOf "other" }] returned arrA.store arrA.store arrA.history) :=
  ⟨{ args := args (rootOf "other"), resulting := result
     constants := fun _ _ _ _ => rfl
     history := rfl
     held := fun _ _ _ _ => rfl
     posts := posts _ _ _ _ },
   unavailable_of_ended _ _ _ _ (rootOf "other") rfl rfl⟩

/-- No parameter of a call that a row carries out in place holds a reference, so
no clause of its return reads through one of the caller's. -/
theorem in_place_no_reference {R : Reader} {src : SourceProgram} {prior earlier : List (Machine SourcePt)}
    {s : StrandId} {made atEnd : Machine SourcePt} {g : Frame SourcePt} {store : Store} {events : List RowEvent}
    {params : List (RootEntry (R.setting src).toRelSetting)} {c : Control SourcePt}
    (ends : CallEnds R src prior s made earlier g store events params atEnd c)
    (noCall : ∀ entry passed dests resume, c ≠ .call entry passed dests resume)
    (noJoin : ∀ dest next, c ≠ .joinOne dest next)
    (noHost : ∀ fn passed waits dest writes next, c ≠ .host fn passed waits dest writes next) :
    ∀ e ∈ params, e.held.targets.isNone = true := by
  intro e he
  cases ends with
  | body entry passed dests resume => exact absurd rfl (noCall entry passed dests resume)
  | joined dest next => exact absurd rfl (noJoin dest next)
  | host fn passed waits dest writes next => exact absurd rfl (noHost fn passed waits dest writes next)
  | inPlace _ _ _ _ _ _ _ _ _ _ _ values =>
    obtain ⟨w, eq⟩ := values e he
    rw [eq]
    rfl

end AtReturn

/-! ## After an act that changes the store -/

namespace AfterWrite

open Kernel StateCounter

/-- An arrival at which no reference is valid is not the one after a write that
spares one: each reference that was valid is written over or ended by it. -/
theorem no_reference_valid_refused {st : Cx} {v : SValuation} {a a' : ArrivalAt cx} {root ver : String}
    {place : SPath} {w : WriteKind}
    (h : ActTaken cx st v a { a' with history := ([] : List Root) } (.write root place w ver)) :
    ∃ p, placeUnder cx st v root place = some p ∧ ∀ r ∈ st.roots, ∀ q held, a.place r.1 = some q →
      a.store.get? q = some held → held.targets.isNone = false → cx.refValid a.history q.root = true →
        q = p ∨ held.endedBy (w.event p) = true := by
  obtain ⟨p, new, _, at_, _, _, _, _, _, _, after, _⟩ := h
  refine ⟨p, at_, fun r hr q held hq there refers valid => ?_⟩
  simp only [historyAfter, validAfter, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at after
  rcases after.1 r hr q hq with same | kept
  · exact .inl same
  · rcases kept held there with none_ | eq
    · exact absurd (refers.symm.trans none_) Bool.false_ne_true
    · rw [valid, Bool.true_and] at eq
      have eq' : false = !held.endedBy (w.event p) := eq
      refine .inr ?_
      cases ended : held.endedBy (w.event p) with
      | true => rfl
      | false => rw [ended] at eq'; exact absurd eq' (by decide)

end AfterWrite

/-! ## In a body

Each program is written with the place its invariant stands at. -/

namespace InBody

open Kernel OwnFixture

def pair (x y : Nat) : Src T := .agg false 0 [lit (u x), lit (u y)]

/-- `r = &x.0; x = (3, 4); invariant r^ == r^;`: the assignment ends `r`, and
the invariant stands before node 3. -/
def ended : Lowered := {
  prog := [{
    locals := [("x", "Pair", .own), ("r", "u64", .ref)],
    nodes := [
      nd [.init "x" (pair 1 2)] [1],
      nd [.formRef "r" (at_ "x" [.field 0])] [2],
      nd [.assign (B "x") (pair 3 4)] [3],
      nd [.scopeExit [["x", "r"]]] [4],
      nd [retStatus 0] []] }] }

/-- The same with `r` formed again after the assignment, before node 4. -/
def formedAgain : Lowered := {
  prog := [{
    locals := [("x", "Pair", .own), ("r", "u64", .ref)],
    nodes := [
      nd [.init "x" (pair 1 2)] [1],
      nd [.formRef "r" (at_ "x" [.field 0])] [2],
      nd [.assign (B "x") (pair 3 4)] [3],
      nd [.formRef "r" (at_ "x" [.field 0])] [4],
      nd [.scopeExit [["x", "r"]]] [5],
      nd [retStatus 0] []] }] }

/-- `b` moved into a call; the invariant that reads it stands before node 2,
where the block ends. -/
def moved : Lowered := {
  prog := [{
      locals := [("b", "Box<u64>", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
        nd [.call 1 [.own (mv (B "b"))] [] [] false] [2],
        nd [.scopeExit [["b"]]] [3],
        nd [retStatus 0] []] },
    releaseFn "Box<u64>"] }

/-- The same with `b` not moved. -/
def kept : Lowered := {
  prog := [{
    locals := [("b", "Box<u64>", .own)],
    nodes := [
      nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
      nd [] [2],
      nd [.scopeExit [["b"]]] [3],
      nd [retStatus 0] []] }] }

/-- A loop entered with `r` ended. Node 3 is its head. -/
def entered : Lowered := {
  prog := [{
    locals := [("x", "Pair", .own), ("r", "u64", .ref), ("c", "bool", .own)],
    nodes := [
      nd [.init "x" (pair 1 2), .init "c" (.leaf (lit (bool false)))] [1],
      nd [.formRef "r" (at_ "x" [.field 0])] [2],
      nd [.assign (B "x") (pair 3 4)] [3],
      nd [] [4],
      nd [.branch (B "c")] [5, 6],
      nd [] [] (some 3),
      nd [.scopeExit [["x", "r", "c"]]] [7],
      nd [retStatus 0] []] }] }

/-- A loop whose body points `r` at a binding of its own and repeats. Node 2
is its head. -/
def repeated : Lowered := {
  prog := [{
    locals := [("x", "u64", .own), ("r", "u64", .ref), ("c", "bool", .own), ("t", "u64", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (u 1))), .init "c" (.leaf (lit (bool false)))] [1],
      nd [.formRef "r" (B "x")] [2],
      nd [] [3],
      nd [.branch (B "c")] [4, 6],
      nd [.init "t" (.leaf (lit (u 2)))] [5],
      nd [.formRef "r" (B "t"), .scopeExit [["t"]]] [] (some 2),
      nd [.scopeExit [["x", "r", "c"]]] [7],
      nd [retStatus 0] []] }] }

/-- `{ let k; { let t; r = &t; } invariant r^ == r^; }`: node 4 ends both
blocks, and the invariant stands between the two ends. -/
def twoBlocks : Lowered := {
  prog := [{
    locals := [("x", "u64", .own), ("r", "u64", .ref), ("k", "u64", .own), ("t", "u64", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (u 1)))] [1],
      nd [.formRef "r" (B "x")] [2],
      nd [.init "k" (.leaf (lit (u 3))), .init "t" (.leaf (lit (u 2)))] [3],
      nd [.formRef "r" (B "t")] [4],
      nd [.scopeExit [["t"], ["k"]]] [5],
      nd [.scopeExit [["x", "r"]]] [6],
      nd [retStatus 0] []] }] }

/-- `if c { bump(&z); invariant r^ == r^; } else { y = (3, 4); }`: the
invariant ends an arm that has no binding of its own, after the call of node
3, and the other arm ends `r`. -/
def afterCall : Lowered := {
  prog := [{
      locals := [("y", "Pair", .own), ("z", "u64", .own), ("c", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "y" (pair 1 2), .init "z" (.leaf (lit (u 0))), .init "c" (.leaf (lit (bool true)))] [1],
        nd [.formRef "r" (at_ "y" [.field 0])] [2],
        nd [.branch (B "c")] [3, 4],
        nd [.call 1 [.ref (B "z")] [B "z"] [] false] [5],
        nd [.assign (B "y") (pair 3 4)] [5],
        nd [.scopeExit [["y", "z", "c", "r"]]] [6],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (u 1)))] [1],
        nd [retUnit] []] }] }

/-- A function that writes `p^`, points `p` at its own local and leaves the
local's block. A postcondition on `p` reads the caller's storage
[MSR-3], so its read is no read of the body's `p`. -/
def rebound : Lowered := {
  prog := [{
      locals := [("z", "u64", .own)],
      nodes := [
        nd [.init "z" (.leaf (lit (u 0)))] [1],
        nd [.call 1 [.ref (B "z")] [B "z"] [] false] [2],
        nd [.scopeExit [["z"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowWrites "p"],
      locals := [("t", "u64", .own)],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (u 1)))] [1],
        nd [.init "t" (.leaf (lit (u 2)))] [2],
        nd [.formRef "p" (B "t"), .scopeExit [["t"]]] [3],
        nd [retUnit] []] }] }

/-- The program with `reads` listed at node `j` of its first body. -/
def listing (L : Lowered) (j : Nat) (reads : List (ClauseRead T)) : Lowered :=
  { L with prog := match L.prog with
    | b :: rest => { b with nodes := b.nodes.modify j fun n => { n with reads } } :: rest
    | [] => [] }

/-- The rules of a program's rejections, with the nodes they are at. -/
def rules (L : Lowered) : List (String × Nat) := (checkOwnership cells L.pr L.prog).map fun r => (r.rule, r.node)

def ok (L : Lowered) : Bool := accepted cells L.pr L.prog && rules L == []

-- With nothing listed each is accepted.
#guard [ended, formedAgain, moved, kept, entered, repeated, twoBlocks, afterCall, rebound].all ok
-- An invariant before a statement: through an ended reference, through one
-- formed again, and of the owner, which the assignment leaves live.
#guard rules (listing ended 3 [{ place := via "r" }]) == [("REF-2", 3)]
#guard ok (listing formedAgain 4 [{ place := via "r" }])
#guard ok (listing ended 3 [{ place := B "x" }])
-- Before the assignment of the same node 2 the reference is valid.
#guard ok (listing ended 2 [{ place := via "r" }])
#guard rules (listing ended 2 [{ place := via "r", after := 1 }]) == [("REF-2", 2)]
-- At a block's end: a moved binding and a live one.
#guard rules (listing moved 2 [{ place := B "b" }]) == [("OWN-17", 2)]
#guard ok (listing kept 2 [{ place := B "b" }])
-- A loop's invariant: entered with the reference ended, and repeated so. The
-- reference is valid just before the second loop.
#guard rules (listing entered 3 [{ place := via "r" }]) == [("REF-2", 3)]
#guard rules (listing repeated 2 [{ place := via "r" }]) == [("REF-2", 2)]
#guard ok (listing repeated 1 [{ place := via "r", after := 1 }])
-- An outer block's end, after the inner block has ended with the referent. At
-- the inner block's end the reference is valid.
#guard rules (listing twoBlocks 4 [{ place := via "r", left := 1 }]) == [("REF-2", 4)]
#guard ok (listing twoBlocks 4 [{ place := via "r" }])
#guard ok (listing twoBlocks 4 [{ place := B "k", left := 1 }])
-- After a call that ends an arm, whose other arm ends the reference, and
-- after the join of the two.
#guard ok (listing afterCall 3 [{ place := via "r", after := 1 }])
#guard rules (listing afterCall 5 [{ place := via "r" }]) == [("REF-2", 5)]

end InBody

/-! ## The premise that a body lists the reads -/

namespace Listing

open Kernel StateCounter OwnFixture

def start : SourcePt := { fn := "f", pos := [1] }
def next : SourcePt := { fn := "f", pos := [3] }

/-- The state in which the invariant is read names `r`. -/
def named : Cx := { names := [("r", "r")] }

/-- The read `r^` in `r^ == r^`. -/
def through : ReadUse := ⟨[], "r", .deref (.name "r"), some false⟩

/-- An edge that passes the invariant `r^ == r^` of `InBody.ended`. -/
def edge : Arrive cx :=
  { src := start, choice := none,
    reads := [{ input := (SPt.of start, []),
                clauses := [.rel (.cmp .eq (.deref (.name "r")) (.deref (.name "r")))] }] }

def code : SrcCode cx := { table := [], nexts := [], order := [], arrivals := [((start, next), [edge])] }

def nodeOf (p : SourcePt) : Option (Nat × Nat) := some (0, p.pos.headD 0)

theorem fails_unlisted :
    ¬ InvariantReadsListed code (fun _ => some named) [] nodeOf InBody.ended.prog := by
  intro h
  have at_ := (h.1 _ (List.mem_singleton.2 rfl) edge (List.mem_singleton.2 rfl)).1 0 _ rfl named rfl
    through (List.mem_cons_self) (by intro b hb; cases hb) (by decide) "r" rfl
  rcases at_ with ⟨i, j, b, node, hat, hb, hn, mem, -⟩ | ⟨i, j, b, node, r, hat, hb, hn, mem, -⟩
  · cases hat; cases hb; cases hn; cases mem
  · cases hat; cases hb; cases hn; cases mem

theorem holds_listed :
    InvariantReadsListed code (fun _ => some named) [] nodeOf
      (InBody.listing InBody.ended 3 [{ place := via "r" }]).prog := by
  refine ⟨fun e he a ha => ?_, fun f hf => by cases hf⟩
  obtain rfl := List.mem_singleton.1 he
  obtain rfl := List.mem_singleton.1 ha
  refine ⟨fun i r hr => ?_, fun r hr => (by cases hr), fun h entering last hp => (by cases hp)⟩
  match i with
  | i + 1 => simp [edge] at hr
  | 0 =>
    simp only [edge, List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    intro st hst u hu _ _ x hx
    cases hst
    have hu' : u ∈ [through, through] := hu
    have : u = through := by simpa using hu'
    subst this
    cases hx
    exact Or.inl ⟨0, 3, _, _, rfl, rfl, rfl, List.mem_singleton.2 rfl, declares_none _ _⟩

/-! Chapter 7 refuses no read of a name that a body does not declare with the
mode of its type, so the premise asks for the mode too. -/

/-- The state has a value of type `u64` for the binding `r`. -/
def typed : Cx :=
  { nodes := [{ name := "v", kind := .val .own, ty := RelProbe.u64 }], roots := [("r", "v")], names := [("r", "r")] }

def valueEdge : Arrive cx :=
  { src := start, choice := none,
    reads := [{ input := (SPt.of start, []), clauses := [.rel (.cmp .eq (.name "r") (.name "r"))] }] }

def valueCode : SrcCode cx := { table := [], nexts := [], order := [], arrivals := [((start, next), [valueEdge])] }

theorem fails_other_mode :
    ¬ InvariantReadsListed valueCode (fun _ => some typed) [] nodeOf
      (InBody.listing InBody.ended 3 [{ place := B "r" }]).prog := by
  intro h
  have at_ := (h.1 _ (List.mem_singleton.2 rfl) valueEdge (List.mem_singleton.2 rfl)).1 0 _ rfl typed rfl
    ⟨[], "r", .name "r", none⟩ (List.mem_cons_self) (by intro b hb; cases hb) (by decide) "r" rfl
  rcases at_ with ⟨i, j, b, node, hat, hb, hn, -, mode⟩ | ⟨i, j, b, node, r, hat, hb, hn, mem, -⟩
  · cases hat
    obtain rfl := Option.some.inj hb
    exact absurd (mode .own rfl "r" rfl).1 (by decide)
  · cases hat; cases hb; cases hn; cases mem

/-! `invariant low: x == x { use (r^ <= 3_u64); }` in the place of that
invariant: its relation reads only the live binding `x`, and its step reads
through the ended reference. -/

def both : Cx := { names := [("r", "r"), ("x", "x")] }

def readX : ReadUse := ⟨[], "x", .name "x", none⟩

def site : ReadSite cx :=
  { input := (SPt.of start, []), clauses := [.rel (.cmp .eq (.name "x") (.name "x"))]
    steps := [.cmp .le (.deref (.name "r")) (.lit 64 false 3)] }

def stepEdge : Arrive cx := { src := start, choice := none, reads := [site] }

def stepCode : SrcCode cx := { table := [], nexts := [], order := [], arrivals := [((start, next), [stepEdge])] }

/-- The reads of the relation alone, and those of the step with them. -/
def relationOnly : Lowered := InBody.listing InBody.ended 3 [{ place := B "x" }]
def withStep : Lowered := InBody.listing InBody.ended 3 [{ place := B "x" }, { place := via "r" }]

theorem site_uses : site.readUses = [readX, readX, through] := rfl

theorem fails_without_step :
    ¬ InvariantReadsListed stepCode (fun _ => some both) [] nodeOf relationOnly.prog := by
  intro h
  have mem_ : through ∈ site.readUses := by
    rw [site_uses]
    simp
  have at_ := (h.1 _ (List.mem_singleton.2 rfl) stepEdge (List.mem_singleton.2 rfl)).1 0 site rfl both rfl
    through mem_ (by intro b hb; cases hb) (by decide) "r" rfl
  rcases at_ with ⟨i, j, b, node, hat, hb, hn, mem, -⟩ | ⟨i, j, b, node, r, hat, hb, hn, mem, -⟩
  · cases hat
    obtain rfl := Option.some.inj hb
    obtain rfl := Option.some.inj hn
    have e := congrArg (fun r : ClauseRead T => r.place.steps.length) (List.mem_singleton.1 mem)
    exact absurd e (by decide)
  · cases hat
    obtain rfl := Option.some.inj hb
    obtain rfl := Option.some.inj hn
    cases mem

theorem holds_with_step :
    InvariantReadsListed stepCode (fun _ => some both) [] nodeOf withStep.prog := by
  refine ⟨fun e he a ha => ?_, fun f hf => by cases hf⟩
  obtain rfl := List.mem_singleton.1 he
  obtain rfl := List.mem_singleton.1 ha
  refine ⟨fun i r hr => ?_, fun r hr => (by cases hr), fun h entering last hp => (by cases hp)⟩
  match i with
  | i + 1 => simp [stepEdge] at hr
  | 0 =>
    simp only [stepEdge, List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    intro st hst u hu _ _ x hx
    cases hst
    rw [site_uses] at hu
    have hu' : u = readX ∨ u = through := by simpa using hu
    rcases hu' with rfl | rfl
    · have at_ : both.names.lookup "x" = some "x" := by decide
      obtain rfl := Option.some.inj (at_.symm.trans hx)
      exact Or.inl ⟨0, 3, _, _, rfl, rfl, rfl, List.mem_cons_self, declares_none _ _⟩
    · have at_ : both.names.lookup "r" = some "r" := by decide
      obtain rfl := Option.some.inj (at_.symm.trans hx)
      exact Or.inl ⟨0, 3, _, _, rfl, rfl, rfl, List.mem_cons_of_mem _ List.mem_cons_self, declares_none _ _⟩

-- The body that leaves the step out is accepted, and the one that lists it is
-- refused.
#guard InBody.ok relationOnly
#guard InBody.rules withStep == [("REF-2", 3)]
-- A multiplicity and the values of a named step are reads too.
#guard ([ProofUse.scaled "n" .le (.deref (.name "r")) (.name "b"), .named "kept" [.name "k", .deref (.name "r")]].map
    fun s => s.readUses.map fun u => (u.root, u.selection.isSome)) ==
  [[("n", false), ("r", true), ("b", false)], [("k", false), ("r", true)]]

-- The site read from an invariant's point of the symbolic code has the reads of
-- its certificate's step after those of its relation, and those of the relation
-- alone where it has no certificate.
def certified : LocalInvariant :=
  { name := "low", rel := .cmp .eq (.name "x") (.name "x"),
    certificate := some [.cmp .le (.deref (.name "r")) (.lit 64 false 3)] }

def usesOf (inv : LocalInvariant) : List (List (String × Bool)) :=
  (localReads [(SPt.of next, (.invariant (SPt.of start) [] inv "low" : Into cx SPt))]).map fun r =>
    r.readUses.map fun u => (u.root, u.selection.isSome)

#guard usesOf certified == [[("x", false), ("x", false), ("r", true)]]
#guard usesOf { certified with certificate := none } == [[("x", false), ("x", false)]]

/-! The invariant of `InBody.twoBlocks`, on the edge from node 4 to node 5: it
is read once the inner block's `t` has left scope and before the outer block's
`k` does. The body has to list the read there: listed before both ends, where
the reference is still valid, it does not meet the premise. -/

def last : SourcePt := { fn := "f", pos := [4] }
def after : SourcePt := { fn := "f", pos := [5] }

def betweenEdge : Arrive cx :=
  { src := last, choice := none,
    reads := [{ input := (SPt.of last, [.leave "t"]),
                clauses := [.rel (.cmp .eq (.deref (.name "r")) (.deref (.name "r")))] }] }

def betweenCode : SrcCode cx :=
  { table := [], nexts := [], order := [], arrivals := [((last, after), [betweenEdge])] }

/-- The body with the read listed at node 4 after the ends of `n` scopes. -/
def endsBefore (n : Nat) : Lowered := InBody.listing InBody.twoBlocks 4 [{ place := via "r", left := n }]

/-- The state before both ends, whose bindings are roots of it, and the one the
edge arrives in, which has neither. -/
def inBoth : Cx := { names := [("r", "r")], roots := [("t", "t"), ("k", "k")] }

def betweenState (p : SPt) : Option Cx := if p.pos == [4] then some inBoth else some named

theorem holds_between :
    InvariantReadsListed betweenCode betweenState [] nodeOf (endsBefore 1).prog := by
  refine ⟨fun e he a ha => ?_, fun f hf => by cases hf⟩
  obtain rfl := List.mem_singleton.1 he
  obtain rfl := List.mem_singleton.1 ha
  refine ⟨fun i r hr => ?_, fun r hr => (by cases hr), fun h entering last hp => (by cases hp)⟩
  match i with
  | i + 1 => simp [betweenEdge] at hr
  | 0 =>
    obtain rfl := Option.some.inj hr
    intro st hst u hu _ _ x hx
    have hst : some inBoth = some st := hst
    cases hst
    have hu' : u ∈ [through, through] := hu
    have : u = through := by simpa using hu'
    subst this
    have at_ : (inBoth.applyAll [.leave "t"]).names.lookup "r" = some "r" := by decide
    obtain rfl := Option.some.inj (at_.symm.trans hx)
    refine Or.inr ⟨0, 4, _, _, { place := via "r", left := 1 }, rfl, rfl, rfl, List.mem_singleton.2 rfl, rfl,
      ?_, Or.inr ⟨[["t"], ["k"]], rfl, ?_, ?_⟩⟩
    · have mode : (inBoth.applyAll [.leave "t"]).modeOf "r" = none := by decide
      intro m hm
      cases mode.symm.trans hm
    · intro xs hxs x hx
      have hxs : xs ∈ [["k"]] := hxs
      obtain rfl := List.mem_singleton.1 hxs
      obtain rfl := List.mem_singleton.1 hx
      exact ⟨⟨inBoth, rfl, by decide⟩, fun _ _ _ _ hp => by cases hp⟩
    · rintro xs hxs x hx ⟨st, hst, root⟩
      have hst : some named = some st := hst
      cases hst
      have none_ : ∀ y, ((named.applyAll []).rootVer y).isSome = false := fun _ => rfl
      cases (none_ x).symm.trans root

theorem fails_before_both :
    ¬ InvariantReadsListed betweenCode betweenState [] nodeOf (endsBefore 0).prog := by
  intro h
  have at_ := (h.1 _ (List.mem_singleton.2 rfl) betweenEdge (List.mem_singleton.2 rfl)).1 0 _ rfl inBoth rfl
    through (List.mem_cons_self) (by intro b hb; cases hb) (by decide) "r" (by decide)
  rcases at_ with ⟨i, j, b, node, hat, hb, hn, mem, -⟩ | ⟨i, j, b, node, r, hat, hb, hn, mem, -, -, judged⟩
  · cases hat
    obtain rfl := Option.some.inj hb
    obtain rfl := Option.some.inj hn
    cases mem
  · cases hat
    obtain rfl := Option.some.inj hb
    obtain rfl := Option.some.inj hn
    obtain rfl := List.mem_singleton.1 mem
    rcases judged with ⟨none_, -⟩ | ⟨scopes, hs, still, -⟩
    · exact none_ [["t"], ["k"]] (List.mem_singleton.2 rfl)
    · have same : scopes = [["t"], ["k"]] := by
        have e := Option.some.inj hs
        injection e with e
        exact e.symm
      subst same
      obtain ⟨⟨st, hst, root⟩, -⟩ := still ["t"] List.mem_cons_self "t" List.mem_cons_self
      have hst : some inBoth = some st := hst
      cases hst
      exact absurd root (by decide)

-- So the read through the ended reference is refused under the listing the
-- premise asks for, and only the other one would accept it.
#guard InBody.rules (endsBefore 1) == [("REF-2", 4)]
#guard InBody.ok (endsBefore 0)

/-! The same edge of a loop's body, whose further iteration comes to the
header with the invariant `r^ == r^`: the outer block's `k` is a root on the
edge and none in the state that enters the loop, so the header reads the
invariant once both blocks have ended. A listing after the inner end alone,
which would admit a reference to `k`, does not meet the premise. -/

def head : HeaderInfo := { name := "H", writes := [] }

def loopEdge : Arrive cx :=
  { betweenEdge with passes := some (head, (SPt.of after, []), (SPt.of last, [.leave "t"])) }

def loopCode : SrcCode cx :=
  { table := [], nexts := [], order := [], arrivals := [((last, after), [loopEdge])] }

theorem fails_inside_loop :
    ¬ InvariantReadsListed loopCode betweenState [] nodeOf (endsBefore 1).prog := by
  intro h
  have at_ := (h.1 _ (List.mem_singleton.2 rfl) loopEdge (List.mem_singleton.2 rfl)).1 0 _ rfl inBoth rfl
    through (List.mem_cons_self) (by intro b hb; cases hb) (by decide) "r" (by decide)
  rcases at_ with ⟨i, j, b, node, hat, hb, hn, mem, -⟩ | ⟨i, j, b, node, r, hat, hb, hn, mem, -, -, judged⟩
  · cases hat
    obtain rfl := Option.some.inj hb
    obtain rfl := Option.some.inj hn
    cases mem
  · cases hat
    obtain rfl := Option.some.inj hb
    obtain rfl := Option.some.inj hn
    obtain rfl := List.mem_singleton.1 mem
    rcases judged with ⟨none_, -⟩ | ⟨scopes, hs, still, -⟩
    · exact none_ [["t"], ["k"]] (List.mem_singleton.2 rfl)
    · have same : scopes = [["t"], ["k"]] := by
        have e := Option.some.inj hs
        injection e with e
        exact e.symm
      subst same
      have at_ : ["k"] ∈ [["t"], ["k"]].drop 1 := List.mem_singleton.2 rfl
      obtain ⟨-, entering⟩ := still ["k"] at_ "k" List.mem_cons_self
      obtain ⟨st, hst, root⟩ := entering rfl head _ _ rfl
      have hst : some named = some st := hst
      cases hst
      exact absurd root (by decide)

/-- `forall kept(k in 0_u64..n^): r^[k] == b`. -/
def ranged : Stated := .range {
  name := "kept"
  binders := [{ var := "k", lo := .lit 64 false 0, hi := .deref (.name "n") }]
  guards := []
  concl := [.cmp .eq (.index (.deref (.name "r")) (.name "k")) (.name "b")] }

-- The premise asks for each read of a range clause: the one of its endpoint
-- and the two of its conclusion, of a referent and of a binding, but not for
-- its bound variable. `InBody` shows how each of the two kinds is judged.
#guard (ranged.readUses.filter fun u => !u.scope.any (·.var == u.root)).map (fun u => (u.root, u.selection.isSome)) ==
  [("n", true), ("r", true), ("b", false)]

end Listing

/-! ## The premise on the count of a range -/

namespace Counts

open Kernel

/-- A range of as many elements as a length above `u64`'s values counts is
excluded. -/
theorem beyond_u64 (b : RunBase) (es : List Place) (n : Nat) (len : es.length = n) (big : 2 ^ 64 ≤ n) :
    ¬ (Held.range b es).counted := by
  intro h
  have h' : es.length < 2 ^ 64 := h
  omega

end Counts

end ClauseReadCounterexamples
