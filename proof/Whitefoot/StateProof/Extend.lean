module

public import Whitefoot.StateProof.Extend.Call
public import Whitefoot.StateProof.Extend.Entry
public import Whitefoot.StateProof.Extend.Header
public import Whitefoot.StateProof.Extend.Join

/-!
# Piece 3 of part L8's proofs: every transfer only adds and keeps a state well formed (#896)

`TransfersExtend` says that a function's entry state is well formed and that
each transfer extends its state and keeps it well formed. Its seven clauses
are statements of their own in `StateStatements.lean`, and
`transfersExtend_of` proves it from them.

This piece proves three of the seven: `ValuesForExtends` and
`LocalInvariantExtends` (`StateProof/Extend/ValuesFor.lean`) and
`EntryWellFormed` (`StateProof/Extend/Entry.lean`). The other four are
pieces of their own over the same lemmas: `StateProof/Extend/Base.lean` for
the operations a transfer is made of, `Reads.lean` for the reads and
`Writes.lean` for the writes. `ActsExtend` is proved in
`StateProof/Extend/Acts.lean` and `CallExtends` in
`StateProof/Extend/Call.lean` (#1709), `HeaderExtends` in
`StateProof/Extend/Header.lean` (#1710) and `JoinExtends` in
`StateProof/Extend/Join.lean` (#1711). `transfersExtend` puts the seven
together.
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what each proves and what it may take.
-/

@[expose] public section


namespace Kernel
namespace StateProof

theorem transfersExtend_of (hentry : EntryWellFormed) (hacts : ActsExtend) (hvalues : ValuesForExtends)
    (hheader : HeaderExtends) (hcall : CallExtends) (hinvariant : LocalInvariantExtends) (hjoin : JoinExtends) :
    TransfersExtend :=
  fun σ derives hl => ⟨hentry σ hl, hacts σ hl, hvalues σ hl, hheader σ derives hl, hcall σ hl,
    hinvariant σ derives hl, hjoin σ hl⟩

end StateProof

theorem transfersExtend : TransfersExtend :=
  StateProof.transfersExtend_of entryWellFormed actsExtend valuesForExtends headerExtends callExtends
    localInvariantExtends joinExtends

end Kernel
