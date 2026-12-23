import Whitefoot.SyntaxProof.WorkedChars
import Whitefoot.Prelude.Records

/-!
# The function fence as literal data

The proof of `InventoryAgreement` (`Prelude/ReadProof.lean`) has the kernel
check facts of these literals, as `SyntaxProof/WorkedData.lean` does for the
worked example: the kernel cannot run the recognizer on the fence. Nothing
here is trusted.
-/

namespace Kernel.Prelude

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The fence's lines as characters. -/
def fenceLines : List (List Char) := lit% functionLines.map String.toList

/-- The fence's bytes. -/
def fenceBytes : Bytes := nats% bytesOf ("\n".intercalate functionLines)

/-- Items `i` to `i + k` of the derivation tree the model gives the fence,
evaluated only natively. -/
private def derivedItems (i k : Nat) : List CTree :=
  ((CTree.ofTreeList (((parseFence functionLines).map Tree.kids).getD [])).drop i).take k

private def items0 : List CTree := lit% derivedItems 0 8
private def items1 : List CTree := lit% derivedItems 8 8
private def items2 : List CTree := lit% derivedItems 16 8
private def items3 : List CTree := lit% derivedItems 24 8
private def items4 : List CTree := lit% derivedItems 32 8
private def items5 : List CTree := lit% derivedItems 40 1000

/-- The items of the fence's first half. -/
def fenceFront : List CTree := items0 ++ (items1 ++ items2)

/-- The items of the fence's second half. -/
def fenceBack : List CTree := items3 ++ (items4 ++ items5)

/-- The items of the fence's derivation tree. -/
def fenceItems : List CTree := fenceFront ++ fenceBack

/-- What a token's judgments read of it: its shape and its characters. -/
abbrev Spelled := Shape × List Char

/-- Each spelling once, the most frequent first, evaluated only natively. -/
private def countedSpellings : List Spelled :=
  let all := (CTree.ctoksList fenceItems).map fun t => (t.shape, t.chars)
  ((all.eraseDups.map fun s => (all.count s, s)).mergeSort fun a b => a.1 ≥ b.1).map (·.2)

/-- The fence's spellings. The fence has some two thousand tokens and a
tenth as many spellings, so its proof judges the spellings. -/
def fenceSpellings : List Spelled := lit% countedSpellings

end Kernel.Prelude
