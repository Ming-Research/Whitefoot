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

## Distinguishing reuse from replacement

The type-only prototype gave a false positive. In
`proof/Whitefoot/FirstCaseState.lean` the history of the first case projects
to `ValidityDigest`, an abbreviation of `List LastBinding` in
`proof/Whitefoot/ValidityDigest.lean`. The instance forwards Lean's list
decision using the derived decision of the project type `LastBinding`.
The earlier `Other.viaEq` also forwards a standard decision. Both belong
among the positive controls.

[52713229951](https://github.com/Ming-Research/Whitefoot/actions/runs/52713229951)
at `d5a5baa573` reproduced the two stacked projections and the alias in a
small model. Lean generated a helper for the instance. Its body applied
`instDecidableEqList` to the derived decision for the element type.
Checking the spelling of the definition or the immediate head of its body
would miss the forwarding. In another case `inferInstanceAs` produced a
list comparison with a custom element dictionary. That expression must
still be rejected.

The same run compiled this example.

```lean
section
local instance (priority := high) generic {α : Type} : BEq α :=
  ⟨fun _ _ => true⟩
theorem altered : ((0 : Nat) == 1) = true := rfl
end
```

The theorem printed `@BEq.beq Nat (@generic Nat)` and had no axioms.
The carrier after opening the binder is a free variable. The head of
`Custom α` is instead a distinct project type constructor.

[52714142262](https://github.com/Ming-Research/Whitefoot/actions/runs/52714142262)
at `ee33d6c24d` removed the two active candidates by name as an experiment.
[52714565559](https://github.com/Ming-Research/Whitefoot/actions/runs/52714565559)
at `304adbbc0d` computed that set by type. It removed the active candidates
together from a temporary copy of the instance extension, compared all
the candidate declarations, including inactive locals, and restored the
original environment in a finally clause. The same global Bool instance
was selected before and after the check. The decision for `LastBinding`
stayed available in the temporary environment.

The probe synthesized a reference on the reduced carrier. For
`Decidable (a = b)` it applied the synthesized `DecidableEq` to those
same operands. It compared this with the candidate applied to the
opened parameters by Lean definitional equality.

| Candidate | Result |
| --- | --- |
| History decision and its generated helper | Both matched the standard list decision |
| Aliased Nat decision | Matched the standard Nat decision |
| Comparison on `Custom α` | Outside the protected carriers |
| Unconstrained `BEq α` | Rejected, no independent reference |
| High-priority global Bool comparison | Rejected, differed from the reference |
| Nat decision implemented by reversing equality | Rejected despite its correct decision type |
| Projected Nat comparison and its field | Both rejected |
| List comparison using the projected Nat comparison | Rejected |

These experiments tested equality on small imported modules. The other
operator families and the cost on the complete model still need the
production check. A missing reference cannot establish standard reuse.

## The complete model and written-out decisions

[52979275789](https://github.com/Ming-Research/Whitefoot/actions/runs/52979275789)
at `816ad4c04f` ran the check with definitional comparison over all
268463 declarations of the model and 52586 of the fixtures. It rejected 14
declarations and no others. All belong to four functions,
`FnArg.decEqList` and `PStep.decEqList` in `proof/Whitefoot/Modules/View.lean`,
`Inst.decEqList` in `proof/Whitefoot/Modules/Composition.lean` and
`Argument.equalList` in `proof/Whitefoot/ArgumentTable.lean`, with the helpers
Lean generates for them. The other operator families gave no false positive.

Each function has type `(a b : List T) → Decidable (a = b)`, where the
project type T is nested in a list of itself. It is written out because the
decision for T needs it by mutual recursion. None is registered as an
instance. It recurses differently from Lean's list decision and does not
unfold to it, so definitional equality cannot accept it.

A decision differs from the other classes checked here. `Decidable p`
holds a proof of p or of its negation, and `instSubsingletonDecidable`
proves any two values of it equal. A `BEq Nat` can return any Boolean. A
`DecidableEq Nat` cannot, so replacing one leaves the meaning of every
statement unchanged. The reversed Nat decision rejected in the table above
was therefore harmless. Its rejection only showed that definitional
equality is narrower than equality.

[52998540390](https://github.com/Ming-Research/Whitefoot/actions/runs/52998540390)
at `094ca5f0dc` reduced this to a type `Tree` whose one constructor takes a
`List Tree`. The definitional rule of `816ad4c04f` rejected its written-out
list decision and the reversed Nat decision. In the same small model, Lean
proved each equal to the standard one by `Subsingleton.elim`. A candidate
rule that leaves decisions to their type accepted both. It still rejected
the numeral, the generic, scoped, unused and projected instances, the
heterogeneous addition, both comparisons on Bool and the list comparison
with a replaced element comparison.

[52998541466](https://github.com/Ming-Research/Whitefoot/actions/runs/52998541466)
at the same commit passed the complete proof check with the candidate rule
over the same 268463 and 52586 declarations. `StandardAxioms` took 80 s on
an EPYC 9V74 and 103 s with the definitional rule on an EPYC 7763. Without
an instance check, on the older and smaller tree of `4dc31cfb43` with
240635 and 48629 declarations, it took 74 s on a 9V74 and 101 s on a 7763.
The trees differ, so these times only bound the added cost loosely.

## Which classes can change a built-in operation

A review found that the class list at `094ca5f0dc` left out `Dvd` and
`NatPow`. On 2026-12-31 we compiled small files with the pinned Lean and
compared the list with the instances of `Init` and `Std`. Each of these
replacements compiled. Over one file holding all of them, `LT Nat` and
`LE Nat`, the checker of `094ca5f0dc` reported only the last two.

| Replacement | What it proves by `rfl` or `trivial` |
| --- | --- |
| `Dvd Nat` | `(2 : Nat) ∣ 3` |
| `NatPow Int` | `(2 : Int) ^ 8 = 0` |
| `Setoid (List Nat)` | `[1] ≈ [2]` |
| `Bind Option` | `(some 1 >>= fun x => some x) = none` |
| `Std.PreorderPackage Bool` | `(true == false) = true` |

`^` on Nat and Int reaches `NatPow` through `instPowNat`, and
`HomogeneousPow` supplies `Pow` in the same way. `Setoid` supplies `≈`.
`Std.PreorderPackage` is a library class that extends `LE`, `LT` and `BEq`,
so its instance supplies all three and no operator class appears in the
type of the declaration. `Monad` stands in the same relation to `Bind`.
The projections of a library class are not declarations of the model, so
the scan does not meet them. The list also held `Xor`, which names no class.

The candidate adds `Dvd`, `NatPow`, `HomogeneousPow`, `HasEquiv`, `Setoid`,
`Functor`, `Pure`, `Bind`, `Seq`, `SeqLeft` and `SeqRight`, and treats a
class as protected when one of its parent structures is. It names classes
with double backquotes, so a name that Lean does not know is an error. In
the small files it rejected every replacement above, `HomogeneousPow Float`,
`Monad Option`, `LT Nat` and `LE Nat` under their own names. It passed
standard forwarding of `NatPow Int`, `Dvd` on an alias of Nat, `Monad
Option` and `Setoid (List Nat)`, and instances of a project type and of a
project type constructor. A replaced `Coe Nat Int` was not chosen for
`((n : Nat) : Int)`, while a replaced `NatCast Int` was, and that class was
already in the list.

We took the operator classes from the notations of `Init/Notation.lean` and
`Init/Core.lean`. We then listed each class that is an instance argument of
an `Init` or `Std` instance giving an operator class on a free carrier. Of
these only `Decidable` stays out on purpose, for the reason above. This
listing missed three classes, corrected under "Which library classes supply an
operator" below.

[53001149417](https://github.com/Ming-Research/Whitefoot/actions/runs/53001149417)
at `4b16750bb5`, a commit kept off the branch, ran the complete proof and
static checks with this candidate. Both passed with no change to the model
and no exemption. `StandardAxioms` took
104 s on a Xeon 8573C, for which we have no earlier reading.

[53003380379](https://github.com/Ming-Research/Whitefoot/actions/runs/53003380379)
at `c8219f6352` ran the retained controls against a checker without `LT`,
`LE`, the added classes and the parent rule. It missed the custom `LT Nat`,
`LE Nat`, `Dvd Nat`, `NatPow Int`, `Setoid (List Nat)`, `Bind Option` and
`Std.PreorderPackage Bool`, and still rejected the older cases. The full
checker rejected all seven under their own names and the controls passed.

## Which carriers are built in

A second review found two gaps in the carriers at `1d0f2bb22f`. An alias of
a type constructor, as in `Bind Opt` with `abbrev Opt (α : Type) := Option α`,
or `Functor (fun α : Type => List α)`, reduced to a lambda that no carrier
name matched. The list of names also left out `Except`, `StateT`, `StateM`,
`ExceptT` and `Id`, in which the model writes its readers and checks. Full
reduction turns all of these but `Except` into functions, so adding their
names would not have been enough.

The check now holds no list of carriers. It unfolds a carrier one definition
at a time, eta reduces it, and stops at the first type or type constructor
that a module of `Init`, `Std` or `Lean` declares, or at a type parameter. A
head whose result is no sort, such as `id` or `Prod.fst`, is unfolded
further. A type the model comes to use is therefore covered without an edit.
A project type stays outside unless it unfolds to a library type. In
`fun α => Option (Same α)` an argument that reduces to the bound variable
counts as that variable, because `Same` may be an alias.

This leaves two limits. A constructor that rearranges its parameter, such as
`fun α => List (α × Nat)`, is not taken for `List`, and neither function
types nor `Prop` are carriers. The class list stays one of operators:
`ForIn` or `MonadStateOf` on a library type is not checked.

[53009784225](https://github.com/Ming-Research/Whitefoot/actions/runs/53009784225)
at `51db760c43` passed the complete proof and static checks with this rule,
with no change to the model and no exemption.
[53009786218](https://github.com/Ming-Research/Whitefoot/actions/runs/53009786218)
at `796de3a0f3`, a commit kept off the branch, ran the extended controls
against both checkers. That of `1d0f2bb22f` missed the alias, the lambda, the
aliased argument and the replaced `Except`, `StateM`, `StateT`, `ExceptT` and
`Thunk` instances. It caught the one on `Id Nat`, which it reduced to Nat.
The new checker rejected all of them and passed the standard forwarding.

## Types that depend on a parameter

Tests at `24baf808df` found that an instance for `BEq s.History`, with
`s : Setting` a parameter, passed the check, and so did one for `BEq (pick b)`
with `pick : Bool → Type` and one for the type field of a project class. Each
can become `BEq Nat` where it is used, and then `0 == 1` is true by `rfl`.
Such a type reduces to a projection or a match that is stuck on the parameter.
The check now treats a stuck type like a type parameter. A project type
applied to one, as `Box s.History`, stays outside.

## Which library classes supply an operator

The same tests showed that a replaced `MonadExcept` or `MonadExceptOf` changes
`<|>`. On 2026-12-31 we listed the classes again with the pinned Lean, over
every registered instance of `Init` and `Std` instead of those on a free
carrier. For each instance that gives a protected class we took the classes of
its instance arguments that are not propositions, and repeated this for the
classes found.

| Class | Gives | In the check |
| --- | --- | --- |
| `MonadExcept`, `MonadExceptOf` | `<|>` of an exception monad | yes, at the monad |
| `EStateM.Backtrackable` | `<|>` of `EStateM` | yes, at the state |
| `Decidable` | equality and order of library types | no, its type fixes it |
| `Hashable` | operators of hash containers | no |
| `Std.Internal.Parsec.Input` | `<|>` of an internal parser | no |

Repeat this when the pinned Lean changes.

## Conversions

`local instance : CoeSort Bool Prop := ⟨fun _ => True⟩` makes
`(false : Bool)` a true statement, without an axiom, and so does a replaced
`Coe Bool Prop`. The check passed both until 2026-12-31. A trial of the rule for
operators on conversions between built-in types also rejected harmless new ones
such as `Coe Nat (List Nat)`, for which Lean has no standard instance to compare
with. The rule below compares only where it has one.

## Loops and state

On 2026-12-31 each of these compiled with the pinned Lean, in a file of its own,
and `#print axioms` reported none. The check of that day examined none of the
classes.

| Replacement | What it proves by `rfl` |
| --- | --- |
| `ForIn m (List Nat) Nat` that returns its start | a `for` loop that adds `[1,2,3]` gives 0 |
| `ForIn' m (List Nat) Nat` that does so | the same, with and without `h :`, as `ForIn` of a list comes from it |
| `MonadStateOf Nat (StateM Nat)` whose `get` gives 7 | `get` run at 1 gives 7 |
| `MonadState Nat (StateM Nat)` whose `get` gives 9 | `get` run at 1 gives 9 |
| `MonadLift Option (StateT Nat Option)` that gives `none` | a lifted `some 1` gives `none` |
| `MonadReaderOf Nat (ReaderT Nat Id)` that gives 7 | `read` run at 1 gives 7 |
| `ToString Nat`, `Hashable Nat` and `Hashable α` that are constant | `toString 1` and `hash 1` are the constant |
| `MonadStateOf S (StateM S)` for a project type `S` | `get` run at `⟨1⟩` gives `⟨7⟩` |
| `ForIn m (List R) R` for a project type `R`, that returns its start | a sum over `[⟨1⟩]` is 0 |

The last two matter most: the model's state and list elements are project types.
A rule that leaves an instance out as soon as one operand is a project type
would miss them.

## The rule for every other class

A list of names would leave the same gap in the next class. So for each class of
the library that has no list of its own the check asks what the library supplies:

- An instance counts if a type that chooses it (no `outParam`) is a library type or
  can become one. An alias counts as what it unfolds to. An instance whose types
  are all the project's is left out, and so are classes of propositions and
  `Decidable`.
- With every such instance erased, the library is asked for the same target, with
  the declaration's own instance parameters at hand and the outputs of the class
  left open, as Lean leaves them. Where it has an instance, the declaration must
  have the same outputs and be definitionally equal to it. A parameter that answers
  by itself is not the library's instance, and the search goes on without it:
  `[Hashable N]` with `abbrev N := Nat` would otherwise hide the one for `Nat`.
- Some classes take part in a search over several. For a conversion the library is
  asked for the pair in all its conversion classes. For `MonadLift`,
  `MonadFunctor`, `MonadControl` and `MonadEval` it is also asked in the class
  that joins several, as `MonadLiftT`. The two must give the same value. For
  `MonadStateOf`, `MonadReaderOf` and `MonadWithReaderOf` it is asked whether the
  monad has a state or an environment at all, since a second one takes over `get`
  or `read`.
- Where the library has no instance for the target as it stands, it may have one at
  some value of its type parameters: `Hashable α`, `Hashable (α × β)` without a
  premise, or `ForIn m (List α) α` with `Pure m` where the library asks for
  `Monad m`. The declaration is refused where its unfolded target unifies with a
  library instance whose premises can hold. Premises are followed to a depth of
  four. `CoeTail Int R` asks for a cast from `Int` to `R`, so it does not refuse
  `Coe α (List α)`.
- Anything else is a meaning the library lacks, and is allowed.

`proof/test-standard-instances.sh` holds 34 replaced instances, those of the table
and the conversions among them, and 27 that must pass.
`.github/test-proof-cache.sh` holds 9 more, each with a false statement that then
holds by `rfl`, and 3 that must pass. The check of main refuses none of these 43
([53056638719](https://github.com/Ming-Research/Whitefoot/actions/runs/53056638719)).
The whole model passes with no exemption
([53056637912](https://github.com/Ming-Research/Whitefoot/actions/runs/53056637912)).

The rule can refuse more than a replacement in two ways:

- Premises that name only parameters, as `Monad m` and `Pure m`, are asked one by
  one, so two that never hold for the same type count as possible.
- A class of the project that extends a class of the library, or has a field of one,
  is refused at its projection. `class Named (α : Type) extends ToString α` gives
  every type with a `Named` a `ToString`, and a `Named Nat` could carry another one
  than the library's. This is so for `BEq` and the operators too.

Four gaps are left:

- All candidates are erased together, so an instance the library could build only
  from another one of the project's on library types finds no reference and is
  allowed.
- Two instances that each add a meaning can replace one together. With a project
  type `M`, `MonadLift Option M` and `MonadLift M (StateT Nat Option)` give a new
  way from `Option` to `StateT Nat Option`, which Lean may take before the
  library's. Neither is wrong alone, and the check looks at single declarations.
- A library instance whose premises need a chain of more than four instances is not
  seen where the target has type parameters.
- A dictionary written inline has no declaration, as before.

## Loops and state

On 2026-12-31 each of these compiled with the pinned Lean, in a file of its own,
and `#print axioms` reported none. The check of that day examined none of the
classes.

| Replacement | What it proves by `rfl` |
| --- | --- |
| `ForIn m (List Nat) Nat` that returns its start | a `for` loop that adds `[1,2,3]` gives 0 |
| `ForIn' m (List Nat) Nat` that does so | the same, with and without `h :`, as `ForIn` of a list comes from it |
| `MonadStateOf Nat (StateM Nat)` whose `get` gives 7 | `get` run at 1 gives 7 |
| `MonadState Nat (StateM Nat)` whose `get` gives 9 | `get` run at 1 gives 9 |
| `MonadLift Option (StateT Nat Option)` that gives `none` | a lifted `some 1` gives `none` |
| `MonadReaderOf Nat (ReaderT Nat Id)` that gives 7 | `read` run at 1 gives 7 |
| `ToString Nat`, `Hashable Nat` and `Hashable α` that are constant | `toString 1` and `hash 1` are the constant |
| `MonadStateOf S (StateM S)` for a project type `S` | `get` run at `⟨1⟩` gives `⟨7⟩` |
| `ForIn m (List R) R` for a project type `R`, that returns its start | a sum over `[⟨1⟩]` is 0 |

The last two matter most: the model's state and list elements are project types.
A rule that leaves an instance out as soon as one operand is a project type
would miss them.

## The rule for every other class

A list of names would leave the same gap in the next class. So for each class of
the library that has no list of its own the check asks what the library supplies:

- An instance counts if a type that chooses it (no `outParam`) is a library type or
  can become one. An alias counts as what it unfolds to. An instance whose types
  are all the project's is left out, and so are classes of propositions and
  `Decidable`.
- With every such instance erased, the library is asked for the same target, with
  the declaration's own instance parameters at hand and the outputs of the class
  left open, as Lean leaves them. Where it has an instance, the declaration must
  have the same outputs and be definitionally equal to it. A parameter that answers
  by itself is not the library's instance, and the search goes on without it:
  `[Hashable N]` with `abbrev N := Nat` would otherwise hide the one for `Nat`.
- Some classes take part in a search over several. For a conversion the library is
  asked for the pair in all its conversion classes. For `MonadLift`,
  `MonadFunctor`, `MonadControl` and `MonadEval` it is also asked in the class
  that joins several, as `MonadLiftT`. The two must give the same value. For
  `MonadStateOf`, `MonadReaderOf` and `MonadWithReaderOf` it is asked whether the
  monad has a state or an environment at all, since a second one takes over `get`
  or `read`.
- Where the library has no instance for the target as it stands, it may have one at
  some value of its type parameters: `Hashable α`, `Hashable (α × β)` without a
  premise, or `ForIn m (List α) α` with `Pure m` where the library asks for
  `Monad m`. The declaration is refused where its unfolded target unifies with a
  library instance whose premises can hold. Premises are followed to a depth of
  four. `CoeTail Int R` asks for a cast from `Int` to `R`, so it does not refuse
  `Coe α (List α)`.
- Anything else is a meaning the library lacks, and is allowed.

`proof/test-standard-instances.sh` holds 30 replaced instances, those of the table
and the conversions among them, and 23 that must pass. The check of main passed
all 30. A first form of the rule let 6 of them pass, which have a type parameter
inside a library type, a weaker premise, or a parameter that hides the library's
instance, and it stopped with an internal error on a seventh, a `ForIn'`.
Run [53053821283](https://github.com/Ming-Research/Whitefoot/actions/runs/53053821283)
has the controls with each of the three checkers.

The whole model passes with no exemption (run
[53053199933](https://github.com/Ming-Research/Whitefoot/actions/runs/53053199933)
at `d63d1a6584`).

The rule can refuse too much in one way: the premises of a library instance are
asked one by one, so two that never hold for the same type count as possible.

Three gaps are left. All candidates are erased together, so an instance the library
could build only from another one of the project's on library types finds no
reference and is allowed. A library instance whose premise needs a chain of more
than four instances is not seen where the target has type parameters. And a
dictionary written inline has no declaration, as before.
