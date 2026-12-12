# Probes behind the plan of part L2's proofs

The Lean files item 504's research ran before the proofs of part L2 were
planned, as they were run, four programs given to the compiler, and the
probes a piece of the proofs ran over the conformance cases before its proof.
`../LEAN-L2.md`, "The proofs", states what they showed. They serve the
items that write those proofs: the strict check of `L2Strict.lean` is the
prototype the certificate piece starts from. Nothing builds them here; the
directory is deleted with `spec/next/`'s research record at the switch, or
earlier once the pieces have merged their own checks.

Each run copied its files into `proof/Fixtures/` on a commit of its own that
no branch holds and asked the engine for the check `proof` on it. A file's
`#eval report …` fails with the values it computed, and `#ms tag in cmd`
(`L2Ms.lean`) fails with the milliseconds `cmd` took to elaborate, so the
summary of the failed build shows both. The build also fails on the fixture
files that `Fixtures.lean` does not import; that is expected of a probe.

| File | What it runs | Run |
| --- | --- | --- |
| `L2Check.lean` | native checks of the statements: floats (`F1`, `W1` to `W4`), recognition off the start productions (`R1`), GIVE-1 (`D1`), the rendering of a mode-word field step (`P1`), the grammar's numbers (`G1`, `G2`), EX-1 (`E1`), the lexer and the segments on all short byte strings (`S1` to `S3`), integer match arms (`M1`) | 47981121705 |
| `L2Check2.lean` | the literal elaborator (`N1`), recognition at a decision's name (`R2`), a token whose shape is not its bytes' (`O1`), a float that rounds to zero (`Z1`), GIVE-1 with a chain read as one initializer (`D2`, `D3`) | 47989594670 |
| `L2Packed.lean`, `L2PackedCheck.lean` | a mirror of the analysis over packed numbers with lazy lists; it agrees with the model natively (`Q1`, `Q2`, run 47989594670), and the kernel did not finish on it | two runs, one stopped by the runner after more than 210 s, one cancelled at 25 minutes |
| `L2Strict.lean`, `L2StrictCheck.lean` | the strict check of certified tables, natively on the model's tables and on tables made wrong (`V1`) | 47993774119 |
| `L2KSFirst.lean` | the kernel on the strict check that `FIRST_2` is closed | 47993782711 |
| `L2KSFollow.lean` | the kernel on the strict check that `FOLLOW_2` is closed | 47993778856 |
| `L2KSConflicts.lean` | the kernel on the strict check that no two arms meet | 47993787011 |
| `L2KStrings.lean` | the kernel comparing the 564 lowered rules' names with literals, and forming each fixed atom's token | 47993791141 |
| `float-cases/` | four programs returning one float literal each, compiled as conformance cases by the active compiler | 47989583779 |
| `RecognizeProbe.lean` | item 874's recognizer that reads no table, compared with `derive` on every token list of every case of the overlay for `RecognitionExact` and `GrammarUnambiguous` (S, C, U), with a control for each; `proof/Syntax.lean` called it and printed its counts | 48539568242 (48536904564 failed to parse it) |

The four literals and what the compiler said of each: `4503599627370509.5_f64`
accepted and `4503599627370510.0_f64` rejected by FORM-7, as FORM-5 reads;
`10000000000000001.1_f64` rejected with the canonical spelling
`10000000000000002.0_f64`, and `10000000000000002.0_f64` accepted, where
FORM-5's fewest bytes and then least bytes select the first.

The files of three earlier kernel runs were not kept: `decide +kernel` on
small facts of the model and on its string-derived data (47981110329), and
on the model's own `firstStep`, `first2?`, `follow2?`, `overlapMasks`,
`strongLL2` and the worked example (47981114739 and 47981129322, neither of
which finished); and of two later ones, lexing EX-1 from literal bytes
(47989606336) and the string-derived example compared with them
(47989588751).
