# Loop permission

When the iterations of one counted loop may overlap: the accumulators, element maps, ranges, certificates and indexed reductions that make them independent.

### decision loop-elements-follow-one-affine-map
A counted loop may overlap when the derivation proves the accesses of any two of its iterations disjoint, whatever the form of their places, or that they accumulate one cell.
- replaced: An element family of direct subscripts only was on main; the owner changed it, because a loop that wrote one field of its own element, or passed its element to a writing helper, was denied although it wrote only element i, and Snowghost kept per-item results in separate arrays.
- rejected: an agent proposed admitting field paths and element borrows but not paths through an element's cells; the owner rejected it, because buffers owned by their items are common in a renderer, and a cell's single owner already separates them.
- replaced: Restricting writes to element maps was on main; the owner changed it, because runtime-width rows and uneven recursive subdivisions could then not use contiguous storage and ordinary helpers without runtime overlap tests.
- rejected: an agent proposed letting a loop that appends once per iteration overlap, each append taking its slot first and the length written at the end; the owner rejected it, because rule, compiler, runtime and proof would need a new access, for mostly short loops and a gain no one measured.
- replaced: admitting only elements under one affine map per root, or subranges of one stride partition, was on main; the owner changed it, because what separates two accesses is a proof about their positions, not the form in which they are written.

### decision element-loops-read-root-measures
A counted loop in the affine-element or proved-range family may read the measures of the root or origin it writes, also through a helper's declared row.
- replaced: Refusing reads of a written root's measures in these families was on main; the owner changed it, because the reads touch descriptor words that no admitted iteration writes, and making the writer hoist the read withheld permission from the same independent work.

### decision apart-certificates-prove-scatter
A counted loop may carry an `apart(i, j) { use ...; }` certificate, an obligation of the one derivation, whose steps take part in proving its iterations' accesses disjoint.
- rejected: an agent proposed making the certificate a checked assertion that the loop is permitted; the owner rejected it, because a holding certificate only proves accesses disjoint, and a permission refused for another reason is reported in the ledger, as for every loop.

### decision apart-names-are-ordered
The first name of `apart(a, b)` is the lower iteration, and a multiplied step may use a product of the body whose domain is proved where each iteration begins.
- replaced: two names that only differ, and products formed before the loop alone, was on main; the owner changed it, because loops that fill rows of a width known only at run time would lose the parallel permission they have today, with no other form to prove it.

### decision a-failing-certificate-rejects
A certificate that does not hold rejects the program.
- rejected: an agent proposed falling back to sequential execution when a certificate fails; the owner rejected it, because the writer wrote the certificate to have its proof checked, and a fallback would leave a wrong proof unreported.

### decision iterations-pass-range-references
An iteration passes its part of the storage as an ordinary range-reference argument, and iterations are separated by the shared path-overlap judgment.
- rejected: an agent proposed exclusive view descriptors, a loan mechanism for loops only, for iteration partitions; the owner rejected it, because ordinary range references carry the same partition and use the common judgment, with no other permission or lifetime mechanism.

### decision loops-reduce-into-indexed-cells
A cell the iterations accumulate is recognized by the values written to it, through any operation row with an accumulation identity or by a mark, in a helper too, a scalar like an element [PAR-4].
- replaced: Refusing every loop in which two iterations may write one cell was on main; the owner changed it, because associativity, commutativity and identity give the sequential result per cell, with no need for distinct target cells.
- replaced: Refusing copied-cell operands and updates inside helper calls was on main; the owner changed it, because both keep the per-cell argument and recover six natural spellings that kept Snowghost below its criterion (data: `research/investigations/indexed-reductions/DESIGN.md`).
- replaced: denying permission through a helper that reads the array's length was on main; the owner changed it, because an accumulation writes elements and no length, so every iteration reads one length.

### decision unsigned-saturating-add-reduces
The operations for scalar and indexed reductions include unsigned saturating addition, with identity zero, and exclude signed saturating addition.
- replaced: Excluding all saturating addition as not associative was on main; the owner changed it, because unsigned saturation gives the sum clamped once to the type's maximum, while signed saturation can clamp before a later contribution of the opposite sign.

### decision indexed-families-take-marks-and-fields
An indexed family may be whole integer or Bool elements or a fixed integer or Bool field of record cells, each with a fixed operation or a fixed constant mark.
- replaced: Only whole elements, written as `set R[e] = R[e] op x`, was on main; the owner changed it, because a constant mark keeps touched cells by idempotence and untouched cells by having no write, and distinct fields are disjoint (data: `research/investigations/indexed-reductions/DESIGN.md`).
