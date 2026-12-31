module

public import Whitefoot.Segments

/-!
# The judgment of a record by the syntactic stages

Segment judgment judges each diagnostic segment of a record on its own; when
every segment of every record passes, the complete derivation stage derives
each whole record [GRAM-2].
-/

@[expose] public section


namespace Kernel

/-- What segment judgment gives a record: for each failing segment, the
failures of its first failing step; and the tokens of every segment. -/
def segmentFailures (kind : RecordKind) (bs : Bytes) : List (List SyntaxFailure) × List Tok :=
  let results := (segments kind bs).map fun (s, e) => judgeSegment kind s ((bs.drop s).take (e - s))
  ((results.map (·.1)).filter fun fs => !fs.isEmpty, results.flatMap (·.2))

/-- The syntactic stage at which a record fails, with its failures, or its
derivation tree when it passes them. -/
inductive RecordVerdict where
  | segment (failing : List (List SyntaxFailure))
  | complete (failure : SyntaxFailure)
  | derived (tree : Tree) (tokens : List Tok)
  deriving Inhabited

-- spec GRAM-2 e0e09f898a116e42
-- spec GRAM-2 13f91179d6756f6d
-- spec GRAM-3 13f91179d6756f6d
-- spec GRAM-4 13f91179d6756f6d
-- spec GRAM-5 13f91179d6756f6d
-- spec GRAM-9 13f91179d6756f6d
/-- The judgment of a record of a kind: each of its segments, then, when they
all pass, the derivation of the whole record [GRAM-2]. -/
def judgeRecord (kind : RecordKind) (bs : Bytes) : RecordVerdict :=
  let (failing, toks) := segmentFailures kind bs
  if !failing.isEmpty then .segment failing
  else
    match derive kind.start toks with
    | .ok n => .derived n toks
    | .error e => .complete e

end Kernel
