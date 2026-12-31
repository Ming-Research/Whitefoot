module

public import Whitefoot.SyntaxStatements

/-!
# The trees of a source with one function for each instance (GRAM-1, FN-6)

The rows run a source that holds a function for each concrete instance. Its
trees are the grammar's, but a function, a constant and a nominal of it have
names the reader computes (`ReadRecords/InstanceNames.lean`), which no lexer
forms. `Tree.Readable` says what still holds of such a tree: it has the
grammar's shape at every node, each token is one the lexer forms or carries a
name the reader gives, a parameter keeps the word its declaration writes, and
two tokens of one spelling differ by their spans.
A tree a record derives is one (`ReadTreesProof.lean`).
-/

@[expose] public section


namespace Kernel

/-- Whether a token carries a name the reader gives. It stands where the source
writes an IDENT or a TYPEID, starts with `@`, and has none of the characters
that mark a held value, a referent and a displaced value. -/
def Tok.given (t : Tok) : Bool :=
  (t.shape == .lower || t.shape == .upper) && t.text.toList.head? == some '@' &&
    t.text.toList.all fun c => c != '#' && c != '^' && c != '$'

/-- Whether a token is one a source the reader builds may hold. -/
def Tok.readable (t : Tok) : Bool := t.shaped || t.given

mutual
/-- Whether every word a parameter of the tree writes itself is one the lexer
forms: its name is a binding's, not one the reader gives. -/
def Tree.paramsShaped : Tree → Bool
  | .leaf _ => true
  | .node p ks => (p != "param" || ks.all fun
      | .leaf t => t.shaped
      | .node .. => true) && Tree.paramsShapedList ks

def Tree.paramsShapedList : List Tree → Bool
  | [] => true
  | k :: ks => k.paramsShaped && Tree.paramsShapedList ks
end

/-- Whether each token has a width and starts after the one before it, the first
at `lo` or later. -/
def ascending : Nat → List Tok → Bool
  | _, [] => true
  | lo, t :: ts => decide (lo ≤ t.start) && decide (t.start < t.stop) && ascending (t.start + 1) ts

/-- A declaration of a source the reader builds. No token stands in it twice,
so a token tells the one node that holds it from the nodes beside it. -/
structure Tree.Readable (d : Tree) : Prop where
  shapes : Shapes (.ref d.prod) [d]
  tokens : ∀ t ∈ d.tokens, t.readable = true
  params : d.paramsShaped = true
  once : d.tokens.Nodup
  wide : ∀ t ∈ d.tokens, t.start < t.stop

end Kernel
