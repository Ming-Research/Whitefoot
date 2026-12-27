import Whitefoot.OwnStatements

/-!
# Which atomic statements are read-only

An atomic statement on a read-only handle writes nothing of the state it opens
[SHARE-2]. Whether the machine runs it read-only is what the header it begins
with says. `HeadersReadOnly` says that the two agree at the guard that takes
effect. It is the part of `HeadersMatchTheirStatements` (`Attempts.lean`) that
the induction over a run reads (`Realized.HeaderFit`), stated here so that the
induction needs no table of stuck reasons.
-/

namespace Kernel

section
variable {Ty : Type} [DecidableEq Ty]

/-- Whether a node's atomic statement names a read-only handle [SHARE-1]. -/
def readOnlyStatement (c : Ctx Ty) (node : Node Ty) : Bool :=
  match node.evs with
  | [.atomicBegin _ h _] => (c.body.placeTy c.tc h).any c.tc.readOnly
  | _ => false

/-- Whether a body's atomic statement with the binding `x` names a read-only
handle. -/
def Body.readsOnly (tc : TypeCells Ty) (b : Body Ty) (x : String) : Bool :=
  b.nodes.any fun node => node.evs.any fun
    | .atomicBegin y h _ => y == x && (b.placeTy tc h).any tc.readOnly
    | _ => false

end

/-- The header a guard takes effect with is read-only exactly where its
statement's handle is, at each point `HeadersMatchTheirStatements` speaks
of. -/
def HeadersReadOnly {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId)
    (h : Atomic) (seen : List (Held × Nat)) (next : P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    Reaches R.code R.env (Machine.start R.code) m → m.ended = none → m.strand? s = some st →
    st.pending = [] → st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers →
    R.nodeOf f.point = some (fn, j) → nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    h.readOnly = readOnlyStatement c node

end Kernel
