import Fixtures.DeclaredPlaces
import Whitefoot.BorrowRoots

/-!
# Which borrows start at storage [REF-1]

`BorrowsStorage` decided on whole programs, function by function. A borrow of a
field through a reference satisfies it, and the same borrow without the
referent step does not, whether the reference is bound once or assigned again.
The condition on a reference that is assigned again is a part of
`ReferencesRead` of its own (`stored`). The last pairs vary the offset of a borrowed subscript: a
bare reference variable stands there as a key's bytes, not as a key set.
-/

namespace BorrowRoots

open Kernel Fixture DeclaredPlaces

/-- Each function's name, with whether its borrows start at storage and
whether it only copies the references whose referent the source fixes. -/
private def judged (prm : RowParams) (text : String) : List (String × Bool × Bool) :=
  ((treeOf text).map fun tree =>
    let src := readSource tree
    src.fns.map fun f =>
      (f.name, (typedExprs f).all fun x => borrowsStorage prm src f x.1 x.2, referencesCopied f)).getD []

private def once (borrow : String) : String := program pairDecl
  ["  let p = make_pair(first: 1_u64);", "  let r = &p;", s!"  let s = {borrow};", "  let e = s^;"]

private def again (borrow : String) : String := program pairDecl
  ["  let p = make_pair(first: 1_u64);", "  let q = make_pair(first: 2_u64);", "  let r = &p;", "  set r = &q;",
    s!"  let s = {borrow};", "  let e = s^;"]

private def keyed (offset : String) : String := program pairDecl
  ["  let p = make_pair(first: 1_u64);", "  let r = &p;", "  let k = &p;", s!"  let s = &r^[{offset}];"]

private def keys (kind : KeyOffset) : RowParams := { DeclaredPlaces.params with key := fun _ _ => some kind }

#eval show IO Unit from do
  let cases_ : List (String × RowParams × String × Bool × Bool) := [
    ("through the referent", DeclaredPlaces.params, once "&r^.left", true, true),
    ("the whole referent", DeclaredPlaces.params, once "&r^", true, true),
    ("a field with no referent step", DeclaredPlaces.params, once "&r.left", false, false),
    ("the variable", DeclaredPlaces.params, once "&r", false, false),
    ("reassigned, through the referent", DeclaredPlaces.params, again "&r^.left", true, true),
    ("reassigned, with no referent step", DeclaredPlaces.params, again "&r.left", false, true),
    ("a key's bytes", keys .bytes, keyed "k", true, true),
    ("a key set at a reference variable", keys .set, keyed "k", false, true),
    ("a key set through a reference", keys .set, keyed "k^", true, true)]
  let bad := cases_.filterMap fun (what, prm, text, storage, copied) =>
    let want := [("make_pair", true, true), ("main", storage, copied)]
    let got := judged prm text
    if got == want then none else some s!"{what}: {repr got}"
  unless bad.isEmpty do throw (IO.userError ("where borrows start:\n" ++ "\n".intercalate bad))

end BorrowRoots
