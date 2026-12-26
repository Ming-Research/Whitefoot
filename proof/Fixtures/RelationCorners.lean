import Fixtures.Relations

/-!
# Corner probes of part L7's relation language

`#guard`s that judge part L7 against chapter 10 of `spec/next/kernel-spec.md`
at corners the probes of `Fixtures/Relations.lean` leave open: reads under the
entry former in a conclusion and in what an exit owes, what a call owes, named
consts at the places other than a requirement and a postcondition, the domain
atom's row, condition 5's keys under the entry former, a route's fresh names,
a range type invariant's binder, and a binding's frame discharge. Each probe
names the sentence its verdict rests on. They reuse the setting and the frame
of `Fixtures/Relations.lean`, and add a frame whose referents shrink and
change variant between the function's entry and the point.
-/

namespace RelProbe

open Kernel

/-! ## A frame whose referents shrink and change variant -/

/-- The place `sb` refers to holds `[1, 50]` at entry and `[1]` at the point;
the place `ops` refers to holds `[Jump 1, Branch 2 3]` at entry and
`[Branch 4 5, Branch 2 3]` at the point. -/
def shrunkPlace : Place := ⟨rootOf "shrunkPlace", []⟩
def opsPlace : Place := ⟨rootOf "opsPlace", []⟩

def insnArr (xs : List Owned) : Owned := .fullArray xs

def cEntry : Store :=
  { roots := [(rootOf "shrunkPlace", .owned (arrV [1, 50])),
              (rootOf "opsPlace", .owned (insnArr [jump 1, branch 2 3]))] }
def cPoint : Store :=
  { roots := [(rootOf "shrunkPlace", .owned (arrV [1])),
              (rootOf "opsPlace", .owned (insnArr [branch 4 5, branch 2 3]))] }

def cFr : RelFrame setting :=
  { entry := cEntry, now := cPoint, history := [rootOf "sb", rootOf "ops"],
    roots := [
      entryOf "sb" (.ref (.arr u64)) (.ref shrunkPlace),
      entryOf "ops" (.ref (.arr .insn)) (.ref opsPlace),
      entryOf "b1" .insn (.owned (branch 7 9)),
      entryOf "b2" .insn (.owned (branch 7 8))] }

/-! ## A read under the entry former is one read at the entry version [MSR-3, REL-4] -/

-- The read `entry(sb^[1])` is defined, at the entry version, where it holds 50.
#guard (Term.entry (.index (deref "sb") (lit 1))).definedIn setting cFr
#guard evalInt setting cFr (.entry (.index (deref "sb") (lit 1))) == some 50
-- REL-4: an instance states each conclusion where the reads it depends on are
-- defined, those its clause's ranges and guards form and those it forms
-- itself. `entry(sb^[x]) <= 9` forms reads at the entry version only, so at
-- x = 1 the conclusion is stated, and false, though the point's `sb^` has no
-- slot 1.
def entryOnly : RangeClause :=
  { name := "was", binders := [{ var := "x", lo := lit 0, hi := lit 2 }], guards := [],
    concl := [.cmp .le (.entry (.index (deref "sb") (n "x"))) (lit 9)] }
#guard !decideRange setting cFr entryOnly

-- REL-3's postcondition row and REL-4: the exit owes the definedness of each
-- read of `entry(x^[0]) <= 9`, reads at the entry version, and then the
-- instance; the body's entry owes none of them.
def entryPost : Contract :=
  { params := ["x"], result := "res", requires := [],
    ensures := [{ route := none, body := .rel (.cmp .le (.entry (.index (deref "x") (lit 0))) (lit 9)) }] }
def entryRef : Term := .deref (.entry (n "x"))
example : owedAtExit entryPost { mayHold := none } false (fun _ => none) =
    [.defined .postcondition 0 entryRef, .defined .postcondition 0 (.index entryRef (lit 0)),
     .holds .postcondition 0 (.rel (.cmp .le (.entry (.index (deref "x") (lit 0))) (lit 9))) none] := rfl
example : owedAtEntry entryPost = [] := rfl

-- MSR-3 makes `entry(ops^[x].Jump.t)` and `entry(ops^[x]).Jump.t` one read at
-- the entry version, distinct from the exit's `ops^[x]`. REL-5 condition 5
-- keys a payload selection by the read up to the value with variants, two keys
-- being one exactly where they are written identically after formation, so a
-- conclusion that the entry element held `Jump` and the exit element holds
-- `Branch` requires one variant at each of two keys, and is formed in either
-- spelling; and the two spellings mean the same.
def opsCtx : PlaceCtx setting :=
  { params := [("ops", .ref (.arr .insn))], written := ["ops"], results := [("res", .insn)] }
def opsAt (x : String) : Term := .index (deref "ops") (n x)
def spelledOutside : Term := .payload (.entry (opsAt "x")) "Jump" "t"
def spelledInside : Term := .entry (.payload (opsAt "x") "Jump" "t")
def movedClause (op : Kernel.Cmp) (wasJump : Term) : RangeClause :=
  { name := "moved", binders := [{ var := "x", lo := lit 0, hi := lit 2 }], guards := [],
    concl := [.cmp op wasJump (.payload (opsAt "x") "Branch" "t")] }
#guard (statedFailure setting opsCtx .postcondition (.range (movedClause .lt spelledOutside))).isNone
#guard (statedFailure setting opsCtx .postcondition (.range (movedClause .lt spelledInside))).isNone
-- At x = 0 the entry element is `Jump 1` and the exit element `Branch 4 5`:
-- `1 < 4` holds and `1 > 4` does not; at x = 1 the entry element is no `Jump`.
#guard decideRange setting cFr (movedClause .lt spelledOutside)
#guard !decideRange setting cFr (movedClause .gt spelledOutside)
#guard !decideRange setting cFr (movedClause .gt spelledInside)

/-! ## What a call owes [REL-3, REL-4, REL-6] -/

-- REL-3's requirement row proves a requirement's reads' domains in the
-- function's entry state after its earlier requirements, and REL-4 owes each
-- read's definedness in the state the row names, so a call owes the
-- requirement's instance and no definedness of its reads.
def indexCallee : Contract :=
  { params := ["a", "x"], result := "res",
    requires := [.rel (.cmp .le (.index (n "a") (n "x")) (lit 10))], ensures := [] }
#guard (owedAtCall indexCallee [n "values", n "i"]).map tag == ["holds 0"]

-- REL-3: each bound variable is in scope in the ranges after its own, and the
-- instance substitutes the arguments: at `a: values, m: j`,
-- `forall r(j in 0..1, t in j..3): a[t] >= m` is `values[t] >= 5` for t in
-- 0..3, false at `values[0] = 3`.
def laterRange : RangeClause :=
  { name := "r",
    binders := [{ var := "j", lo := lit 0, hi := lit 1 }, { var := "t", lo := n "j", hi := lit 3 }],
    guards := [], concl := [.cmp .ge (.index (n "a") (n "t")) (n "m")] }
def laterCallee : Contract :=
  { params := ["a", "m"], result := "res", requires := [.range laterRange], ensures := [] }
#guard match owedAtCall laterCallee [n "values", n "j"] with
  | [.holds _ 0 (.range c) none] => !decideRange setting fr c
  | _ => false

/-! ## Formation [REL-2, REL-5] -/

-- REL-2: a named const of an integer type is a constant, a value of a relation
-- at every place, so a loop header invariant, a local invariant and a type
-- invariant may compare with one.
def loopCtx : PlaceCtx setting := { live := [("i", u64)], consts := ["N"] }
#guard (statedFailure setting loopCtx .headerInvariant (.rel (.cmp .le (n "i") (n "N")))).isNone
#guard (statedFailure setting loopCtx .localInvariant (.rel (.cmp .le (n "i") (n "N")))).isNone
#guard (typeInvariantFailure setting { invCtx with consts := ["N"] } []
  (.rel "capped" "w" (.cmp .le (.field (n "w") "lo") (n "N")))).isNone

-- REL-1 and REL-5 condition 1: a domain atom is the domain predicate of one
-- row of the operation table at its operands; `+` has no row over `Pair`.
#guard failsWith .requirement (.rel (.defined "+defined" (n "p") (lit 1))) 1 .semantic

-- REL-5 condition 3: a route binds each field to a fresh name; a name the
-- block's definitions give is not fresh.
#guard (blockFormed setting reqCtx
  { defines := [{ name := "cc", rhs := .bare (lit 5) }], requires := [],
    ensures := [{ route := some (route "Branch" [{ field := "c", bound := "cc" }]),
                  body := .rel (.cmp .lt (n "cc") (lit 3)) }] }).map
  (fun e => (e.condition, e.stage)) == some (3, .resolution)

-- REL-5 condition 4: a type invariant's relation reads its binder; a range
-- clause whose ranges read the binder reads it.
#guard (typeInvariantFailure setting invCtx []
  (.range "w" { name := "spread",
                binders := [{ var := "x", lo := .field (n "w") "lo", hi := .field (n "w") "hi" }],
                guards := [], concl := [.cmp .ge (n "x") (lit 0)] })).isNone

/-! ## A binding's frame discharge [REL-6] -/

-- REL-6, third bullet: a formal's postcondition that an integer read ends
-- equal to its entry value is derived from the actual's row writing nothing
-- that overlaps that read, a routed one included, and one that states the
-- equality as `unchanged` [MSR-3] included.
def routedKeep : Contract :=
  { params := ["x"], result := "res", requires := [],
    ensures := [{ route := some (route "Branch" [{ field := "c", bound := "cc" }]),
                  body := .rel (.cmp .eq (len (deref "x")) (.entry (len (deref "x")))) }] }
def unchangedKeep : Contract :=
  { params := ["x"], result := "res", requires := [],
    ensures := [{ route := none, body := .rel (.unchanged (len (deref "x"))) }] }
def quietActual : Contract := { params := ["y"], result := "out", requires := [], ensures := [] }
#guard (bindingOwed routedKeep quietActual fun _ => true).isEmpty
#guard (bindingOwed unchangedKeep quietActual fun _ => true).isEmpty

/-! ## Meaning at the corners [REL-1, REL-4, MSR-3] -/

-- REL-1: a range clause holds when its conclusions hold at every tuple within
-- its half-open ranges; a range whose end is below its start has none.
#guard decideRange setting fr
  { name := "none", binders := [{ var := "x", lo := lit 3, hi := lit 1 }], guards := [],
    concl := [.cmp .lt (lit 1) (lit 0)] }
-- REL-1: `==` of two values of one enum compares their tags and, where both
-- hold V, each part of V's payload: `Branch(7, 9)` and `Branch(7, 8)` differ.
#guard evalRel setting cFr (.cmp .eq (n "b1") (n "b2")) == some false
#guard evalRel setting cFr (.cmp .ne (n "b1") (n "b2")) == some true
-- REL-4 through a referent: a payload selection of a store's element is
-- defined only where the element holds the variant, at the version read.
#guard !(Term.payload (.index (deref "ops") (lit 0)) "Jump" "t").definedIn setting cFr
#guard evalInt setting cFr (.payload (.index (deref "ops") (lit 0)) "Branch" "c") == some 5
#guard evalRel setting cFr (.isV (.entry (.index (deref "ops") (lit 0))) false "Jump") == some true
#guard evalRel setting cFr (.isV (.index (deref "ops") (lit 0)) false "Jump") == some false
-- MSR-3: `P unchanged` compares the exit's selection with the entry's: the
-- element that changed variant is not unchanged, the other is.
#guard evalRel setting cFr (.unchanged (.index (deref "ops") (lit 0))) == some false
#guard evalRel setting cFr (.unchanged (.index (deref "ops") (lit 1))) == some true

-- MSR-3: a subscript inside the former is read at the version its own
-- spelling selects. `cur^` is 1 at entry and 0 at the point, so
-- `entry(sb^[cur^])` is the entry array's element 0, `entry(sb^[entry(cur^)])`
-- its element 1, and `entry(sb^[res])` reads a result, which has no entry
-- version, at the exit.
def curPlace : Place := ⟨rootOf "curPlace", []⟩
def curFr : RelFrame setting :=
  { entry := { roots := (rootOf "curPlace", .owned (u 1)) :: cEntry.roots },
    now := { roots := (rootOf "curPlace", .owned (u 0)) :: cPoint.roots },
    history := [rootOf "sb", rootOf "cur"],
    roots := [
      entryOf "sb" (.ref (.arr u64)) (.ref shrunkPlace),
      entryOf "cur" (.ref u64) (.ref curPlace),
      entryOf "res" u64 (.owned (u 1))] }
#guard evalInt setting curFr (.entry (.index (deref "sb") (deref "cur"))) == some 1
#guard evalInt setting curFr (.entry (.index (deref "sb") (.entry (deref "cur")))) == some 50
#guard evalInt setting curFr (.entry (.index (deref "sb") (n "res"))) == some 50

/-! ## The order of a relation's reads [REL-4] -/

-- From left to right, each read after the reads of its prefixes and then of
-- its subscripts, so of `a[i[0]] < b` the reads of `a`, of `i` and of `i[0]`
-- come before the read of `a[i[0]]`, and `b` is last.
#guard (Rel.cmp .lt (.index (n "a") (.index (n "i") (lit 0))) (n "b")).reads.isEqv
  [n "a", n "i", .index (n "i") (lit 0), .index (n "a") (.index (n "i") (lit 0)), n "b"] Term.beq

end RelProbe
