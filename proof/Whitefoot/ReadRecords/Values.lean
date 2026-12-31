module

public import Whitefoot.ReadRecords.Types
public import Whitefoot.Literals

/-!
# Written const values (CONST-2)

A `cvalue` is read into prefix order. A character literal is the number of its
scalar value, and a STRING the text its items denote [FORM-5].
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (CVTok)

/-- The integer a literal's body spells, when it is an optional `-` before
decimal digits. -/
def bodyInt (cs : List Char) : Option Int :=
  match cs with
  | '-' :: ds => if ds.isEmpty || !ds.all Char.isDigit then none
      else some (-(Int.ofNat (decimalOf ds)))
  | ds => if ds.isEmpty || !ds.all Char.isDigit then none
      else some (Int.ofNat (decimalOf ds))

/-- A `literal` token's value. -/
def literalValue (t : Tok) : Option CVTok :=
  match literalShape? t with
  | some .unit => some .unitLit
  | some (.char item suffix) => some (.num (Int.ofNat item.value) suffix)
  | some _ =>
    (splitSuffix t.text.toList).map fun (body, suffix) =>
      match bodyInt body with
      | some i => .num i suffix
      | none => .float (charsText body) suffix
  | none => none

/-- The text a STRING token denotes. -/
def stringText (t : Tok) : Option String :=
  (stringItems t.text).map fun items => charsText (items.map fun i => Char.ofNat i.value)

/-- The field names a construction writes: its own IDENTs. A path to the
type's name has its IDENTs in `type_path`. -/
def fieldNames (n : Tree) : List String := ((leaves n).filter (satisfies · .ident)).map (·.text)

/-- A `cvalue`. A construction's own TYPEIDs are its type's name, when no path
gives it, and its variant. -/
def valueAt : Nat → Where → Tree → Got (List CVTok)
  | 0, w, n => ([], unreadNode w n)
  | fuel + 1, w, n =>
    let rs := (children n "cvalue").map (valueAt fuel w)
    let below := (rs.map (·.1)).flatten
    let met := Met.join (rs.map (·.2))
    if writes n "[" then (.list rs.length :: below, met)
    else if writes n "(" then
      let args := readTargs w (child? n "targs")
      let own := (leaves n).filter (satisfies · .typeid)
      let (names, variant, use) := match child? n "type_path" with
        | some p =>
          let ns := pathNames (leaves p)
          (ns, own.head?, pathUse w .typeName (pathOf ns) (nodeSpan w.file p))
        | none => (own.take 1, own[1]?, {})
      let head := spanOf w.file (names ++ ((child? n "targs").map Tree.tokens).getD [])
      let q := pathOf names
      (.construct q (args.1.map spelledToks) (variant.map (·.text)) (fieldNames n) :: below,
        use ++ args.2 ++
        { roots := [{ cls := .initializer,
                      head := some { tok := .name q args.1.length, sites := { argument := head } },
                      items := args.1.flatten }] } ++ met)
    else
      match leaves n with
      | [t] =>
        if satisfies t .ident then ([.ident t.text], {})
        else match literalValue t, stringText t with
          | some v, _ => ([v], {})
          | none, some s => ([.str s], {})
          | none, none => ([], unreadNode w n)
      | _ => ([], unreadNode w n)

def readValue (w : Where) (n : Tree) : Got (List CVTok) := valueAt (steps n) w n

end Kernel.ReadRecords
