# What a Lean import retains about a local instance

Whitefoot #2378, 2026-12-30. These probes used the repository pin
`leanprover/lean4:v4.35.0` (eb6cafb729), Linux, one compiler thread and
two small roots named `Whitefoot` and `Fixtures` in a scratch directory.
The commits below contain the complete temporary workflow and inputs.
The probes copied the repository's `proof/StandardAxioms.lean` unchanged
for the control. They did not build the full model.

## A true statement with a misleading spelling

Inside `namespace Probe` in the Whitefoot module we compiled

```lean
section
local instance (priority := high) crookedOne : OfNat Nat 1 := ⟨Nat.zero⟩
theorem altered : (0 : Nat) = 1 := rfl
end
```

In [52711345570](https://github.com/Ming-Research/Whitefoot/actions/runs/52711345570)
at `b003ee17ef`, printing the elaborated theorem showed
`@OfNat.ofNat Nat (nat_lit 1) crookedOne` on the right and the standard
instance at zero on the left. The two sides both reduce to zero.
`#print axioms` reported no axioms. The stock checker passed. A separate
`#synth OfNat Nat 1` printed `instOfNatNat 1` even in that section.
The expression in the theorem establishes what it used.

This first run warned about the reducibility of a separate class-valued
`def` marked with `attribute [local instance]`. We changed it to an
`abbrev` in the next two runs and kept warnings enabled.

## What can be checked after the section ends

[52711710525](https://github.com/Ming-Research/Whitefoot/actions/runs/52711710525)
at `e03623b050` compiled the roots to separate `.olean` files, then
imported them. With the usual interpretation of the numerals,
`example : (0 : Nat) = 1 := rfl` failed at the proof. The old checker
accepted all 6 and 60 declarations of the two roots. The following
results came from the imported modules' `constNames` and the corresponding
declaration types. The active column is `isInstanceCore` in the importing
command, outside the namespace.

| Declaration | Active | Type evidence |
| --- | --- | --- |
| `Probe.crookedOne` | no | `OfNat Nat 1` |
| `Probe.unused`, `Probe.hidden` | no | `BEq Bool`, `LT String` |
| `Probe.scopedInt` | no | `Add Int`, selected when opening `Probe` |
| `Other.indirect` | no | a class alias over a carrier projected from a record reduces to `Add Nat` |
| `Other.Wrapped.op`, `Other.projected` | no | both the projection and the dictionary taken from the field return `BEq String` |
| anonymous local in Fixtures | no | `BEq (List Nat)` |
| `Other.het` | no | `HAdd Int Nat Int` |
| `Other.instOfNatCustom` | yes | `OfNat Other.Custom n`, with a natural number index |

The alias of `DecidableEq` in `Other.viaEq` reduced to
`(a b : Other.Alias) → Decidable (a = b)`. Inspect the decision's
proposition after opening the binders. An ordinary proof of equality
and a decision about an unrelated project predicate are separate cases.

## Default target trial

[52712111928](https://github.com/Ming-Research/Whitefoot/actions/runs/52712111928)
at `28603163c3` used a minimal Lake package with a precompiled shared
library and the default `StandardAxioms` target. The three
`lake build --wfail` exits were 0, 1 and 0.

1. The original checker passed the counterexamples.
2. We appended a prototype to the checker and replayed the same roots.
   It opened function types with `forallTelescopeReducing`, reduced the
   result and carrier heads with `whnf` under full transparency, and
   inspected `Decidable` for equality. The workflow required diagnostics
   for ten separate declarations, including the alias of `DecidableEq`
   and both forms of projection. Lean also reported a generated helper
   of `viaEq`.
3. With the prototype still enabled, standard numerals, an `OfNat` for a
   new structure and a project-defined `PointReading Nat` passed.

The prototype tested only the classes and first carrier of this sample.
A production check needs the relevant argument positions of each operator
and a full-model run. These small builds give no cost estimate for that run.

## Boundary

The module list identifies the source even when a declaration is in an
unrelated namespace. Checking every declaration with a protected instance
type also covers an unused dictionary or a field returning one. It cannot
establish which of them were ever registered locally.

The second run also printed `Probe.inlineOnly : Nat`. A term-level
`letI : OfNat Nat 1 := ⟨Nat.zero⟩` inside it had become an inline
`OfNat.mk` argument to `OfNat.ofNat`. There was no separate instance
declaration to inspect. A declaration policy alone gives no assurance
about arbitrary inline dictionaries or the meaning of every definition.
Review of statements and definitions remains necessary.

In the repository, `proof/lakefile.lean` makes `StandardAxioms` a default
target. Both `fast.yml` and `proof.yml` use `.github/proof-check.sh` for
the complete build with `--wfail`. A part builds only its requested
targets. The join or the unsplit build checks the two roots together.
No trial input is needed by those workflows.
