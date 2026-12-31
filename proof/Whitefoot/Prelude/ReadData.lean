module

public meta import Whitefoot.Literal
public meta import Whitefoot.SyntaxProof.WorkedData
public import Whitefoot.SyntaxProof.WorkedChars
public import Whitefoot.Prelude.Records

/-!
# The function fence as literal data

The proof of `InventoryAgreement` (`Prelude/ReadProof.lean`) has the kernel
check facts of these literals, as `SyntaxProof/WorkedData.lean` does for the
worked example: the kernel cannot run the recognizer on the fence. Nothing
here is trusted. No program runs the literals, so they are noncomputable and
Lean compiles none of them.
-/

@[expose] public section


namespace Kernel.Prelude

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The fence's lines as characters. -/
noncomputable def fenceLines : List (List Char) := lit% functionLines.map String.toList

/-- The fence's bytes. -/
noncomputable def fenceBytes : Bytes := nats% bytesOf ("\n".intercalate functionLines)

/-- Items `i` to `i + k` of the derivation tree the model gives the fence,
evaluated only natively. -/
def derivedItems (i k : Nat) : List CTree :=
  ((CTree.ofTreeList (((parseFence functionLines).map Tree.kids).getD [])).drop i).take k

noncomputable def items0 : List CTree := lit% derivedItems 0 8
noncomputable def items1 : List CTree := lit% derivedItems 8 8
noncomputable def items2 : List CTree := lit% derivedItems 16 8
noncomputable def items3 : List CTree := lit% derivedItems 24 8
noncomputable def items4 : List CTree := lit% derivedItems 32 8
noncomputable def items5 : List CTree := lit% derivedItems 40 1000

/-- The items of the fence's first half. -/
noncomputable def fenceFront : List CTree := items0 ++ (items1 ++ items2)

/-- The items of the fence's second half. -/
noncomputable def fenceBack : List CTree := items3 ++ (items4 ++ items5)

/-- The items of the fence's derivation tree. -/
noncomputable def fenceItems : List CTree := fenceFront ++ fenceBack

/-- What a token's judgments read of it: its shape and its characters. -/
abbrev Spelled := Shape × List Char

/-- Each spelling once, the most frequent first, evaluated only natively. -/
def countedSpellings : List Spelled :=
  let all := (CTree.ctoksList (derivedItems 0 1000)).map fun t => (t.shape, t.chars)
  ((all.eraseDups.map fun s => (all.count s, s)).mergeSort fun a b => a.1 ≥ b.1).map (·.2)

/-- The fence's spellings. The fence has some two thousand tokens and a
tenth as many spellings, so its proof judges the spellings. -/
noncomputable def fenceSpellings : List Spelled := lit% countedSpellings

end Kernel.Prelude
