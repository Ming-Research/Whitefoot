import Whitefoot.TypeProof.Interface
import Fixtures.Chapter6Testing

/-! # A value initializer's binder in its own block, and an operation's operand diagnostics (#1320)

TYPE-6's visibility table (`spec/next/kernel-spec.md`, after line 994)
makes a local binding visible "after the complete statement that declares
it, through the end of its block", so a value initializer's binder is not
visible in the block it opens, at any depth of nesting and wherever that
statement stands. Condition 5 refuses a nested declaration that shadows a
competing declaration "live there"; a binding is live from its
initialization [OWN-17], and the binder is not visible there, so a
declaration of the same spelling inside the initializer's block shadows
nothing. After its statement the binder is visible again.

An operation call's operands are each judged once at their own sites
[TYPE-5], whatever list the operation row is asked about [OP-7].
-/

namespace Kernel.Modules.Fixtures.ValueBinderScope

open Kernel.Modules
open Kernel.Modules.Fixtures.Chapter6Testing

def key : Inst := ⟨.decl bundleModule "main", [], []⟩

def mainScope (p : Program) : Option Kernel.NameScope :=
  (definitionOf p key.fn).map fun (m, f, d) => Kernel.NameScope.of fixtureParams l3Fixture p m f d

def visibleAt (p : Program) (x : String) (i : Nat) : Bool :=
  match mainScope p with
  | none => false
  | some sc =>
    match Kernel.lookup sc (Kernel.placeBaseUse (place x (cat 1 2)) (some i)) with
    | .ok (.local _) => true
    | _ => false

def boundTo (p : Program) (k : String × Kernel.Point × Kernel.ScopeKey) (t : Kernel.Ty) : Bool :=
  match mainScope p with
  | none => false
  | some sc =>
    ((Kernel.typeDecl sc (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)).2.locals.lookup k).any fun lt =>
      match lt.mt with
      | .owned u => u == t
      | _ => false

def rejectsAt (p : Program) (rule : String) (s : Site) : Bool :=
  match runProbe p with
  | .reject r => r.rule == rule && r.site == s
  | _ => false

def imin (s : Site) (x y : AtomW) : CallW := callW (here "imin") s [("", x), ("", y)]

def one (a : Nat) : AtomW := lit "1" "u8" (cat a (a + 4))

/-- `let v = value { let v = 1_u8; give v; }; let w = v;` -/
def innerSame : Program :=
  constructed [mainWith
    [stmt (.letValue "v" 0) (cat 800 805),
     stmt (.letE "v" (.atom (one 810))) (cat 806 815) [0],
     stmt (.give (.atom (rd "v" (cat 822 823)))) (cat 816 824) [0],
     stmt (.letE "w" (.atom (rd "v" (cat 834 835)))) (cat 830 836)]]

-- The inner `v` shadows nothing, since the outer one is neither visible
-- nor live in its own block; the block's `give v` reads the inner one and
-- delivers its `u8` to the outer one, which `w` reads after the statement.
#guard !visibleAt innerSame "v" 1
#guard runProbe innerSame == .accept
#guard boundTo innerSame ("v", some 1, .block [0]) Kernel.Ty.u8
#guard boundTo innerSame ("v", some 0, .block []) Kernel.Ty.u8
#guard boundTo innerSame ("w", some 3, .block []) Kernel.Ty.u8

/-- `let v = value { let w = value { give imin(v, 1_u8); }; give w; };` -/
def nestedSelf : Program :=
  constructed [mainWith
    [stmt (.letValue "v" 0) (cat 800 805),
     stmt (.letValue "w" 0) (cat 806 811) [0],
     stmt (.give (.call (imin (cat 820 840) (rd "v" (cat 825 826)) (one 828)))) (cat 815 841) [0, 0],
     stmt (.give (.atom (rd "w" (cat 850 851)))) (cat 845 852) [0]]]

-- A block nested in the initializer's block is still part of the statement.
#guard !visibleAt nestedSelf "v" 2
#guard visibleAt nestedSelf "w" 3
#guard rejectsAt nestedSelf "TYPE-5" (cat 825 826)

/-- `for x in 0..3 { let v = value { give imin(v, 1_u8); }; }` -/
def loopSelf : Program :=
  constructed [mainWith
    [stmt (.forLoop none "x" (lit "0" "u64" (cat 801 806)) (lit "3" "u64" (cat 808 813)) 0) (cat 800 860),
     stmt (.letValue "v" 0) (cat 815 820) [0],
     stmt (.give (.call (imin (cat 825 845) (rd "v" (cat 830 831)) (one 833)))) (cat 822 846) [0, 0]]]

-- The statement's own block is the one below the block that holds it.
#guard !visibleAt loopSelf "v" 2
#guard rejectsAt loopSelf "TYPE-5" (cat 830 831)

/-- `for x in 0..3 { let v = value { give 1_u8; }; let z = imin(v, 1_u8); }` -/
def loopAfter : Program :=
  constructed [mainWith
    [stmt (.forLoop none "x" (lit "0" "u64" (cat 801 806)) (lit "3" "u64" (cat 808 813)) 0) (cat 800 870),
     stmt (.letValue "v" 0) (cat 815 820) [0],
     stmt (.give (.atom (one 825))) (cat 822 831) [0, 0],
     stmt (.letE "z" (.call (imin (cat 840 860) (rd "v" (cat 845 846)) (one 848)))) (cat 835 861) [0]]]

-- Controls: after its statement the binder is visible through the rest of
-- its block, and an operation over it takes the table's result.
#guard visibleAt loopAfter "v" 3
#guard runProbe loopAfter == .accept
#guard boundTo loopAfter ("v", some 1, .block [0]) Kernel.Ty.u8
#guard boundTo loopAfter ("z", some 3, .block [0]) Kernel.Ty.u8

/-- `let z = imin(&q, r);` with neither `q` nor `r` declared. -/
def twoMissing : Program :=
  constructed [mainWith
    [stmt (.letE "z" (.call (imin (cat 810 830) (.borrow (place "q" (cat 816 817))) (rd "r" (cat 819 820)))))
      (cat 800 831)]]

def stagedAt (p : Program) (s : Site) : Nat :=
  ((Kernel.moduleStaged fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) bundleModule).filter
    fun (_, r) => r.site == s).length

-- Each operand's failed lookup is reported once at its own site, the first
-- operand's first, and the call reports nothing of its own.
#guard stagedAt twoMissing (cat 816 817) == 1
#guard stagedAt twoMissing (cat 819 820) == 1
#guard stagedAt twoMissing (cat 810 830) == 0
#guard rejectsAt twoMissing "TYPE-5" (cat 816 817)

end Kernel.Modules.Fixtures.ValueBinderScope
