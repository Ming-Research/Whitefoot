import Fixtures.DeclaredPlaces
import Whitefoot.Prelude.Maps

/-!
# A held key set selects no map entries

A borrow that selects entries by `keys^` stands beside a moved field. The atom that the
statement's second row forms is taken alone, by the row and by the acts, with the step read
as a key set. A reference to the entries would depend on the binding that holds the copied
key set (`entriesBorrow?`), so neither forms one, and the code does not go on there. Under
a name the source can write, the same binding would give such a reference.
-/

namespace HeldKeySets

open Kernel Fixture DeclaredPlaces

private def act : ActId := ([], 0)
private def at_ (x : String) : Place := .binding act x

private def text (offset : String) : String :=
  program ("nocopy struct Token {\n  number: u64;\n}\n\nnocopy struct Pair {\n  h: Token;\n}\n\n" ++
    "fn fill(entries: &Entries<u8>, h: Token) -> result: u64 reads(entries) {\n  return entries^.len;\n}\n\n" ++
    "fn walk(m: &ConcurrentHashMap<u8>, keys: &KeySet, q: Pair) -> result: u64 reads(m), reads(keys) {\n" ++
    s!"  let r = fill(entries: &m^[{offset}], h: move q.h);\n  return r;\n}\n\n") []

/-- The names in scope, one of them given to the binding that holds the copied set. -/
private def names : List (String × String) :=
  [("m", "m"), ("keys", "keys"), ("q", "q"), ("kept", "#held0"), ("#held0", "#held0")]

private def statement (offset : String) : Option (Source × Tree) := do
  let src := readSource (← treeOf (text offset))
  let f ← src.fn? "walk"
  return (src, (← stmtAt f.body [0]).stmt)

/-- The borrow among a statement's operands. -/
private def borrowIn (s : Tree) : Option Tree :=
  ((rowExprs s).flatMap operandsOf).find? fun a => a.kids.any (·.prod == "borrow_expr")

private def chosen : Prelude.KeySet := ⟨2, 18, [[1], [2]]⟩

private def store : Store :=
  { acts := [act], roots := [((at_ "table").root, .owned (.emptyMap 0)), ((at_ "set").root, .owned chosen.owned),
      ((at_ "m").root, .ref (at_ "table") [at_ "a"]), ((at_ "keys").root, .ref (at_ "set") [at_ "b"]),
      ((at_ "#held0").root, .owned chosen.owned)] }

/-- The reference the row of an atom forms: whether it depends on the held set, and its
accesses' number. Or why the row stops. -/
private def rowGives (src : Source) (atom : Tree) : Except String (Bool × Nat) :=
  let prm : RowParams := { DeclaredPlaces.params with key := fun _ _ => some .set }
  let row : Row Unit := withAtom prm src act names 60 atom fun h => .write (at_ "result") h (.finish (.goto ()))
  match execRow {} row store [] with
  | .stuck why => .error why
  | .ok s events _ =>
    match s.root? (at_ "result").root with
    | some h => .ok (h.selectors.contains (at_ "#held0"), events.length)
    | none => .error "no result"

private def actsGive (atom : Tree) : Option Nat :=
  let rd : ActReads firstCaseStateSetting :=
    { names, litTy := fun _ => none, exprTy := fun _ => some (firstCaseStateSetting.int 64 false), key := fun _ => some .set }
  (atomActs rd "x" 60 atom).map (·.1.length)

/-- An atom's words, and what its row and its acts give. -/
private def judged (src : Source) (atom : Tree) : String × String × Option Nat :=
  (" ".intercalate (atom.tokens.map (·.text)), match rowGives src atom with
    | .ok (held, n) => s!"held {held}, {n} events"
    | .error why => why, actsGive atom)

/-- The borrow as it is written and as the second row has it. -/
private def borrows : Option (List (String × String × Option Nat)) := do
  let (src, s) ← statement "keys^"
  let m ← partMove? names s
  guard (m.held.map (·.1) == ["#held0", "#held1"])
  return [judged src (← borrowIn s), judged src (← borrowIn m.stmt)]

#guard borrows == some [
  ("& m ^ [ keys ^ ]", "held false, 5 events", some 6),
  ("& m ^ [ #held0 ]", "entries selected outside a borrow", none)]

-- The binding itself is a key set: a name that is no held one makes the reference, which
-- depends on it.
#guard ((statement "kept").bind fun (src, s) => (borrowIn s).map (judged src)) ==
  some ("& m ^ [ kept ]", "held true, 4 events", some 5)

end HeldKeySets
