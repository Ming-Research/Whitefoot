module

public import Whitefoot.ReadProgram.Parallel
public import Whitefoot.BorrowRoots

/-!
# How the source uses its reference variables [REF-1, OWN-1]

A borrow starts at storage, and a variable whose referent the source fixes is
only copied or gone through. A program that writes another form gets no
verdict from the reader.
-/

@[expose] public section

namespace Kernel.ReadProgram

/-- Whether no binding that a body owns is one whose referent the source
fixes, for the bodies read under the name of the function. -/
def Parallel.ownersApart (r : Parallel) (f : SourceFn) : Bool :=
  let bs := r.calls.points.bodies
  (List.range bs.prog.length).all fun i =>
    (bs.parts[i]?.map Prod.fst).getD "" != f.name ||
      (bs.prog[i]?).all fun b => (b.params ++ b.locals).all fun q => !(q.2.2 == .own && knownReference f q.1)

/-- Whether every function of the source uses its references in the forms the
language has. -/
def Parallel.referencesFit (r : Parallel) : Bool :=
  let src := r.code.base.source
  src.fns.all fun f => referencesCopied f &&
    (typedExprs f).all (fun x => borrowsStorage r.code.base.params src f x.1 x.2) && r.ownersApart f

end Kernel.ReadProgram
