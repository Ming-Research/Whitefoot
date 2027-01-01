module

public import Whitefoot.Forms
public import Whitefoot.ReadRecords.ExprsProof
public import Whitefoot.DescribeProof.RootTypes.Restored
public import Whitefoot.DescribeProof.Expressions.OperandTrees
public import Whitefoot.StateReading
public import Whitefoot.ReadProgram.Functions
public import Whitefoot.ViewsProof.Pairs

/-!
# The reads a call's borrow offsets make, from the source

A borrow evaluates the offsets and range endpoints written in its place, and each of them
may subscript another place [GRAM-13, OP-4]. A second row that goes on from held values no
longer writes these reads, so two calls that differ in them can have one row [WIN-3]. Here
they are read from the call the source writes at that point and stage (`writtenCallAt`),
each with the argument that supplies it.

`mem_borrowReads` says that the list has every read of every argument's offsets and nothing
else. `source_offsets_apart` says what the acceptance of [EFF-5] gives of a site whose list
is the source's: no read is left out, none is another argument's, and each is apart from
every write of the other arguments.
-/

@[expose] public section

namespace Kernel

/-! ## The atoms under an offset -/

/-- The offset of a subscript, or both endpoints of a range. -/
def stepAtoms (step : Tree) : List Tree :=
  step.kids.flatMap fun k =>
    if k.prod == "atom" then [k]
    else if k.prod == "range_tail" then k.kids.filter (·.prod == "atom")
    else []

/-- A read or move has a direct place. A borrow names its place
inside the borrow expression, even when used as an offset. -/
def offsetPlace (a : Tree) : Option Tree :=
  match ReadRecords.child? a "borrow_expr" with
  | some b => ReadRecords.child? b "place"
  | none => ReadRecords.child? a "place"

/-- The offset atoms written in the place an atom names. -/
def nestedAtoms (a : Tree) : List Tree :=
  match offsetPlace a with
  | some p => p.kids.flatMap stepAtoms
  | none => []

/-- An atom of one token reads no place. -/
def literalAtom (a : Tree) : Bool :=
  a.kids.all fun
    | .leaf _ => true
    | .node .. => false

/-- `OffsetRead a t`: evaluating the offset `a` reads what the atom `t` names. -/
inductive OffsetRead : Tree → Tree → Prop where
  | self {a : Tree} (named : literalAtom a = false) : OffsetRead a a
  | inner {a u t : Tree} (mem : u ∈ nestedAtoms a) (read : OffsetRead u t) : OffsetRead a t

/-- The atoms an offset reads, the ones that choose its place first. -/
def atomReads : Nat → Tree → List Tree
  | 0, _ => []
  | n + 1, a => (nestedAtoms a).flatMap (atomReads n) ++ if literalAtom a then [] else [a]

private theorem size_le_list : ∀ {ts : List Tree} {k : Tree}, k ∈ ts → k.size ≤ Tree.sizeList ts
  | [], _, h => by cases h
  | t :: ts, k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [Tree.sizeList]
      omega
    · have small := size_le_list h
      simp only [Tree.sizeList]
      omega

private theorem kid_lt {t k : Tree} (h : k ∈ t.kids) : k.size < t.size := by
  cases t with
  | leaf => cases h
  | node p ks =>
    have small := size_le_list (ts := ks) h
    simp only [Tree.size]
    omega

private theorem size_pos (t : Tree) : 0 < t.size := by
  cases t <;> simp [Tree.size]

private theorem stepAtoms_lt {step u : Tree} (h : u ∈ stepAtoms step) : u.size < step.size := by
  obtain ⟨k, mem, inside⟩ := List.mem_flatMap.mp h
  have small := kid_lt mem
  split at inside
  · rw [List.mem_singleton.mp inside]
    exact small
  · split at inside
    · exact Nat.lt_trans (kid_lt (List.mem_filter.mp inside).1) small
    · cases inside

theorem nestedAtoms_lt {a u : Tree} (h : u ∈ nestedAtoms a) : u.size < a.size := by
  unfold nestedAtoms at h
  split at h
  · next p found =>
    obtain ⟨step, mem, inside⟩ := List.mem_flatMap.mp h
    refine Nat.lt_trans (stepAtoms_lt inside) (Nat.lt_trans (kid_lt mem) ?_)
    unfold offsetPlace at found
    split at found
    · rename_i b borrow
      exact Nat.lt_trans (kid_lt (t := b) (List.mem_of_find?_eq_some found))
        (kid_lt (t := a) (List.mem_of_find?_eq_some borrow))
    · exact kid_lt (t := a) (List.mem_of_find?_eq_some found)
  · cases h

theorem mem_atomReads : ∀ (n : Nat) (a t : Tree), a.size ≤ n → (t ∈ atomReads n a ↔ OffsetRead a t)
  | 0, a, _, small => absurd (size_pos a) (Nat.not_lt.mpr small)
  | n + 1, a, t, small => by
    unfold atomReads
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨u, mem, h⟩ := List.mem_flatMap.mp h
        have less := nestedAtoms_lt mem
        exact .inner mem ((mem_atomReads n u t (by omega)).mp h)
      · split at h
        · cases h
        · next named =>
          rw [List.mem_singleton.mp h]
          exact .self (by simpa using named)
    · intro h
      cases h with
      | self named => exact List.mem_append_right _ (by simp [named])
      | inner mem read =>
        have less := nestedAtoms_lt mem
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, mem, (mem_atomReads n _ t (by omega)).mpr read⟩)

/-! ## The reads of a call's arguments -/

/-- Each read the offsets of a call's borrows make, with the index of the argument. -/
def borrowReads (args : List Tree) : List (Nat × Tree) :=
  (borrowOccurrences args).flatMap fun (i, o) => (atomReads o.size o).map (i, ·)

theorem mem_borrowReads {args : List Tree} {i : Nat} {t : Tree} :
    (i, t) ∈ borrowReads args ↔ ∃ a o, args[i]? = some a ∧ o ∈ offsetsOf a ∧ OffsetRead o t := by
  unfold borrowReads
  constructor
  · intro h
    obtain ⟨⟨j, o⟩, occurs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨u, mem, eq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨a, arg, offset⟩ := mem_borrowOccurrences.mp occurs
    exact ⟨a, o, arg, offset, (mem_atomReads _ _ _ (Nat.le_refl _)).mp mem⟩
  · rintro ⟨a, o, arg, offset, read⟩
    exact List.mem_flatMap.mpr ⟨(i, o), mem_borrowOccurrences.mpr ⟨a, arg, offset⟩,
      List.mem_map.mpr ⟨t, (mem_atomReads _ _ _ (Nat.le_refl _)).mpr read, rfl⟩⟩

/-- Resolve each occurrence by its position in the ordered read list, supplying
the argument number and atom. Failure to resolve any occurrence fails the list. -/
abbrev OffsetTargets := Nat → Nat → Tree → Option (List CodePath)

def targetGroup (path : OffsetTargets) (x : (Nat × Tree) × Nat) : Option (List (Nat × CodePath)) :=
  (path x.2 x.1.1 x.1.2).map fun ps => ps.map (x.1.1, ·)

/-- Keep all targets of each occurrence together, including equal repeated reads. -/
def resolvedReads (path : OffsetTargets) (args : List Tree) : Option (List (Nat × CodePath)) :=
  ((borrowReads args).zipIdx.mapM (targetGroup path)).map List.flatten

private theorem mapM_both {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by
    rw [List.mapM_nil] at h
    cases h
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, here, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, rest, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨there, back⟩ := mapM_both rest
    constructor
    · intro u mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨y, List.mem_cons_self, here⟩
      · obtain ⟨z, inside, eq⟩ := there u mem
        exact ⟨z, List.mem_cons_of_mem _ inside, eq⟩
    · intro z mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨x, List.mem_cons_self, here⟩
      · obtain ⟨u, inside, eq⟩ := back z mem
        exact ⟨u, List.mem_cons_of_mem _ inside, eq⟩

private theorem ordered_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ys.length = xs.length ∧ ∀ (k : Nat) x, xs[k]? = some x → f x = ys[k]? := by
    intro xs
    induction xs with
    | nil =>
      intro ys h
      rw [List.mapM_nil] at h
      cases h
      exact ⟨rfl, by simp⟩
    | cons a xs ih =>
      intro ys h
      rw [List.mapM_cons] at h
      obtain ⟨y, here, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨zs, rest, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨len, atIndex⟩ := ih rest
      refine ⟨by simp [len], ?_⟩
      intro k x hx
      cases k with
      | zero => cases hx; exact here
      | succ k => exact atIndex k x hx

/-- A successful reconstruction consists of one group per occurrence in order.
The target at position j in that group has the occurrence's supplier. -/
theorem resolvedReads_complete {path : OffsetTargets} {args : List Tree} {reads : List (Nat × CodePath)}
    (found : resolvedReads path args = some reads) :
    ∃ groups : List (List (Nat × CodePath)), reads = groups.flatten ∧ groups.length = (borrowReads args).length ∧
      ∀ (k : Nat) i t, (borrowReads args)[k]? = some (i, t) →
        ∃ ps, path k i t = some ps ∧ groups[k]? = some (ps.map (i, ·)) ∧
          ∀ j : Nat, (ps.map (i, ·))[j]? = ps[j]?.map (i, ·) := by
  unfold resolvedReads at found
  obtain ⟨groups, mapped, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨len, atIndex⟩ := ordered_mapM mapped
  refine ⟨groups, rfl, by simpa using len, ?_⟩
  intro k i t h
  have hx : (borrowReads args).zipIdx[k]? = some ((i, t), k) := by
    simp [List.getElem?_zipIdx, h]
  have eq := atIndex k _ hx
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp h
  have inside : k < groups.length := by simpa [len] using bound
  have hg := List.getElem?_eq_getElem inside
  rw [hg] at eq
  unfold targetGroup at eq
  obtain ⟨ps, named, same⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨ps, named, hg.trans (congrArg some same.symm), fun _ => List.getElem?_map⟩

private theorem flatten_position {α : Type} (groups : List (List α)) {n : Nat} {x : α}
    (atOutput : groups.flatten[n]? = some x) :
    ∃ (k j : Nat) (g : List α), groups[k]? = some g ∧ g[j]? = some x ∧
      n = (groups.take k).flatten.length + j := by
  induction groups generalizing n with
  | nil => simp at atOutput
  | cons g gs ih =>
    rw [List.flatten_cons] at atOutput
    by_cases early : n < g.length
    · rw [List.getElem?_append_left early] at atOutput
      exact ⟨0, n, g, rfl, atOutput, by simp⟩
    · have later := Nat.le_of_not_lt early
      rw [List.getElem?_append_right later] at atOutput
      obtain ⟨k, j, group, atGroup, inside, pos⟩ := ih atOutput
      refine ⟨k + 1, j, group, atGroup, inside, ?_⟩
      simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
      omega

/-- The output position determines a group and a position within it, even
when equal reads occur several times or an earlier group has no targets. -/
theorem resolvedReads_position {path : OffsetTargets} {args : List Tree} {reads : List (Nat × CodePath)}
    (found : resolvedReads path args = some reads) {n i : Nat} {p : CodePath}
    (atOutput : reads[n]? = some (i, p)) :
    ∃ (groups : List (List (Nat × CodePath))) (k j : Nat) (t : Tree) (ps : List CodePath),
      reads = groups.flatten ∧ (borrowReads args)[k]? = some (i, t) ∧
      path k i t = some ps ∧ groups[k]? = some (ps.map (i, ·)) ∧
      ps[j]? = some p ∧ n = (groups.take k).flatten.length + j := by
  obtain ⟨groups, flat, len, complete⟩ := resolvedReads_complete found
  rw [flat] at atOutput
  obtain ⟨k, j, g, group, inside, pos⟩ := flatten_position groups atOutput
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp group
  have within : k < (borrowReads args).length := by omega
  obtain ⟨⟨a, t⟩, h⟩ : ∃ pair, (borrowReads args)[k]? = some pair :=
    ⟨_, List.getElem?_eq_getElem within⟩
  obtain ⟨ps, named, eq, targets⟩ := complete k a t h
  rw [eq] at group
  cases group
  rw [targets] at inside
  obtain ⟨q, target, same⟩ := Option.map_eq_some_iff.mp inside
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨groups, k, j, t, ps, flat, h, named, eq, target, pos⟩

/-- Membership projection for the separation judgment. -/
theorem resolvedReads_attributed {path : OffsetTargets} {args : List Tree} {reads : List (Nat × CodePath)}
    (found : resolvedReads path args = some reads) {i : Nat} {p : CodePath} (mem : (i, p) ∈ reads) :
    ∃ k t ps, ∃ j : Nat, (borrowReads args)[k]? = some (i, t) ∧ path k i t = some ps ∧ ps[j]? = some p := by
  obtain ⟨_, atOutput⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_, k, j, t, ps, _, atSource, named, _, target, _⟩ := resolvedReads_position found atOutput
  exact ⟨k, t, ps, j, atSource, named, target⟩

/-! ## The call a source point makes -/

/-- The call recovered at a point and stage is the one expression the source writes there:
the statement's, or that of the result item the stage evaluates. -/
theorem writtenCallAt_source {prm : RowParams} {src : Source} {fn : SourceFn} {pos : SPos} {phase : Nat}
    {expr written : Tree} (found : writtenCallAt prm src fn pos phase expr = some written) :
    ∃ s original, stmtAt fn.body pos = some s ∧ rowExprs original = [written] ∧
      (original = s.stmt ∨ ∃ es i second e, listStage? prm src fn.name s.stmt phase = some (es, i, second) ∧
        es[i]? = some e ∧ original = .node "return_stmt" [e]) := by
  unfold writtenCallAt at found
  obtain ⟨s, here, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨original, stage⟩, form, found⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨s, original, here, ?_, ?_⟩
  · dsimp only at found
    split at found
    · next w one =>
      split at found
      · cases found
        exact one
      · cases found
    · cases found
  · unfold writtenSource at form
    split at form
    · cases form
      exact .inl rfl
    · obtain ⟨⟨es, i, second⟩, stage_, form⟩ := Option.bind_eq_some_iff.mp form
      obtain ⟨e, item, form⟩ := Option.bind_eq_some_iff.mp form
      try dsimp only at form
      obtain ⟨_, form⟩ := Option.ite_none_right_eq_some.mp form
      cases form
      exact .inr ⟨es, i, second, e, stage_, item, rfl⟩

/-- Select the declaration as the unmarked row does. The arguments paired
by callOf may already have default names and may be truncated. Neither
projection is evidence of the operands or names the writer supplied. -/
def operandDeclaration (prm : RowParams) (src : Source) (caller : String) (written : Tree) :
    Option (String × List String) :=
  match callOf prm src written with
  | some (g, _) => some (g.name, g.params)
  | none => (instanceOf? prm src caller none written).map fun (t, _) => (t.name, t.params.map Prod.fst)

/-- Keep the original call children for GRAM-8 and the ordinal of each
operand for EFF-5. A bad label changes only the former judgment. -/
def writtenArguments (prm : RowParams) (src : Source) (caller callee : String) (written : Tree) :
    Option (List Tree × List String) := do
  let (name, params) ← operandDeclaration prm src caller written
  let [.node "call" kids] := written.kids | none
  if name == callee && (callArgs kids).length == params.length then some (kids, params) else none

theorem writtenArguments_at {prm : RowParams} {src : Source} {caller callee : String} {written : Tree}
    {kids : List Tree} {params : List String}
    (found : writtenArguments prm src caller callee written = some (kids, params)) :
    operandDeclaration prm src caller written = some (callee, params) ∧
    written.kids = [.node "call" kids] ∧ (callArgs kids).length = params.length ∧
    (callArgs kids).map Prod.snd = operandsOf written := by
  unfold writtenArguments at found
  obtain ⟨⟨name, names⟩, target, found⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at found
  split at found
  · rename_i ck shape
    split at found
    · rename_i valid
      simp only [Bool.and_eq_true, beq_iff_eq] at valid
      cases found
      have eq := valid.1
      subst name
      exact ⟨target, shape, valid.2, by simp [operandsOf, shape]⟩
    · cases found
  · cases found

/-- The borrow reads of the call of `callee` that the source writes at a point, from the
expression `expr` its row at `phase` evaluates. -/
def sourceReads (path : OffsetTargets) (prm : RowParams) (src : Source) (fn : SourceFn) (pos : SPos)
    (phase : Nat) (expr : Tree) (callee : String) : Option (List (Nat × CodePath)) := do
  let written ← writtenCallAt prm src fn pos phase expr
  let (kids, _) ← writtenArguments prm src fn.name callee written
  resolvedReads path ((callArgs kids).map Prod.snd)

/-- Whether a site lists exactly the borrow reads of the call the source writes, in order. -/
def CallSite.readsSource (site : CallSite) (path : OffsetTargets) (prm : RowParams) (src : Source)
    (fn : SourceFn) (pos : SPos) (phase : Nat) (expr : Tree) : Bool :=
  sourceReads path prm src fn pos phase expr site.callee == some site.borrowOffsets

-- spec EFF-5 6976b8d963d284c0
/-- Where a site lists the source's borrow reads and [EFF-5] accepts the call, each offset
and endpoint an argument evaluates is listed under that argument and apart from every write
of another, a move included, and the site lists no other read. -/
theorem source_offsets_apart {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {callee : Boundary T K}
    {o : OverlapAt T} {site : CallSite} {path : OffsetTargets} {prm : RowParams} {src : Source}
    {fn : SourceFn} {pos : SPos} {phase : Nat} {expr : Tree}
    (reads : site.readsSource path prm src fn pos phase expr = true) (ok : (callOperandCheck o callee site).isNone = true) :
    ∃ written, writtenCallAt prm src fn pos phase expr = some written ∧
      (∀ i p, (i, p) ∈ site.borrowOffsets →
        ∃ k t ps, ∃ j : Nat, (borrowReads (operandsOf written))[k]? = some (i, t) ∧ path k i t = some ps ∧ ps[j]? = some p) ∧
      ∀ (k : Nat) i t, (borrowReads (operandsOf written))[k]? = some (i, t) →
        ∃ ps, path k i t = some ps ∧ ∀ p ∈ ps, (i, p) ∈ site.borrowOffsets ∧
          ∀ e ∈ callAccesses callee site.args, e.arg ≠ i → e.access.write = true → o.disjoint p e.access.path = true := by
  have found := beq_iff_eq.mp reads
  unfold sourceReads at found
  obtain ⟨written, recovered, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨kids, params⟩, supplied, found⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at found
  rw [(writtenArguments_at supplied).2.2.2] at found
  obtain ⟨groups, flat, _, complete⟩ := resolvedReads_complete found
  refine ⟨written, recovered, fun _ _ mem => resolvedReads_attributed found mem, ?_⟩
  intro k i t h
  obtain ⟨ps, named, group, _⟩ := complete k i t h
  refine ⟨ps, named, ?_⟩
  intro p hp
  have mem : (i, p) ∈ site.borrowOffsets := by
    rw [flat]
    exact List.mem_flatten.mpr ⟨_, List.mem_of_getElem? group, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
  exact ⟨mem, fun e effect other write => ViewsProof.borrow_offset_apart ok mem effect other write⟩

end Kernel

namespace Kernel.ReadProgram

open Modules (PStep AtomW PlaceW)

/-- Resolving the binding itself does not replay earlier subscript reads. -/
def PlaceScope.FreshOffsets (sc : PlaceScope) : Prop :=
  ∀ x t m b, sc.binding x = some (t, m, b) → b.offsets = []

theorem RecordBody.fresh_offsets {r : RecordBody} {I : ChapterInput} {flow : ReferenceFacts}
    {pos : SPos} {i j prior : Nat} {positions : List (String × Sym)}
    {captures : List (Modules.Site × Sym)} {raw : Query Ty → Bool} {use : CallUse}
    (made : r.atUse I flow pos i j prior positions captures raw = some use) :
    use.places.FreshOffsets := by
  unfold RecordBody.atUse at made
  split at made
  · contradiction
  · cases made
    intro x t m b binding
    dsimp only [RecordBody.places] at binding
    split at binding
    · obtain ⟨_, _, binding⟩ := Option.bind_eq_some_iff.mp binding
      cases binding
      rfl
    · obtain ⟨⟨_, _⟩, _, binding⟩ := Option.bind_eq_some_iff.mp binding
      try dsimp only at binding
      split at binding
      · cases binding
        rfl
      · obtain ⟨_, target, binding⟩ := Option.bind_eq_some_iff.mp binding
        obtain ⟨_, _, binding⟩ := Option.bind_eq_some_iff.mp binding
        cases binding
        unfold TargetReading.targets at target
        obtain ⟨_, _, target⟩ := Option.bind_eq_some_iff.mp target
        obtain ⟨_, _, target⟩ := Option.bind_eq_some_iff.mp target
        obtain ⟨_, _, target⟩ := Option.bind_eq_some_iff.mp target
        obtain ⟨_, _, target⟩ := Option.bind_eq_some_iff.mp target
        cases target
        rfl

theorem StatementReader.fresh_offsets {s : StatementReader} {j prior : Nat} {use : CallUse}
    (used : s.useAt j prior = some use) : use.places.FreshOffsets := by
  unfold useAt at used
  dsimp only at used
  exact RecordBody.fresh_offsets used

/-- A successful resolution extends every base alternative by the same suffix.
Only the steps written here supply offsets, even for a previously formed reference. -/
theorem PlaceScope.read_parts {sc : PlaceScope} {p : PlaceW} {actual : ActualPlaces}
    (fresh : sc.FreshOffsets) (found : sc.read p = some actual) :
    sc.offsets p.steps = some actual.offsets ∧
    ∃ ty mode, ∃ (base : ActualPlaces) (below : List RStep), sc.binding p.base = some (ty, mode, base) ∧
      actual.paths = base.paths.map fun q => { q with steps := q.steps ++ below } := by
  cases p with
  | mk x ss site =>
    rw [PlaceScope.read] at found
    obtain ⟨⟨ty, mode, base⟩, binding, found⟩ := Option.bind_eq_some_iff.mp found
    try dsimp only at found
    split at found
    all_goals try contradiction
    all_goals
      obtain ⟨below, _, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨offsets, named, found⟩ := Option.bind_eq_some_iff.mp found
      try dsimp only at found
      repeat' first
        | (obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp found
           cases result
           exact ⟨by simpa only [fresh _ _ _ _ binding, List.nil_append] using named, ty, _, base, below, binding, rfl⟩)
        | split at found

/-- Every target of a held reference is translated in the order supplied by the
ownership state. Every translated path resolves back to its original location. -/
theorem TargetReading.targets_paths {env : TargetReading} {st : AState Ty} {key : String} {actual : ActualPlaces}
    (found : env.targets st key = some actual) :
    (Kernel.resolve st ⟨.binding key, [.deref]⟩).mapM env.path = some actual.paths ∧
      ∀ p ∈ actual.paths, ∃ l ∈ Kernel.resolve st ⟨.binding key, [.deref]⟩, env.resolve p = some l := by
  letI : DecidableEq Ty := Ty.decEq
  unfold TargetReading.targets at found
  obtain ⟨h, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨paths, named, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  refine ⟨named, ?_⟩
  intro p hp
  obtain ⟨l, mem, path⟩ := (mapM_both named).2 p hp
  refine ⟨l, mem, ?_⟩
  unfold TargetReading.path at path
  obtain ⟨_, _, path⟩ := Option.bind_eq_some_iff.mp path
  obtain ⟨_, _, path⟩ := Option.bind_eq_some_iff.mp path
  try dsimp only at path
  split at path
  · obtain ⟨_, _, path⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨_, ok, path⟩ := Option.bind_eq_some_iff.mp path
    cases path
    unfold guard at ok
    split at ok
    · next test => exact beq_iff_eq.mp test
    · contradiction
  · obtain ⟨⟨_, _⟩, _, path⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨_, _, path⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨_, _, path⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨_, ok, path⟩ := Option.bind_eq_some_iff.mp path
    cases path
    unfold guard at ok
    split at ok
    · next test => exact beq_iff_eq.mp test
    · contradiction

/-- A group with no storage must come from a folded constant. A held
reference contributes every target at the occurrence's event prefix. -/
theorem RecordBody.offset_origin {r : RecordBody} {I : ChapterInput} {flow : ReferenceFacts}
    {pos : SPos} {i j prior : Nat} {positions : List (String × Sym)}
    {captures : List (Modules.Site × Sym)} {raw : Query Ty → Bool} {use : CallUse}
    {p : PlaceW} {actual : ActualPlaces}
    (made : r.atUse I flow pos i j prior positions captures raw = some use)
    (read : use.places.read p = some actual) :
    flow.atOccurrence j prior = some use.state ∧
      ((actual.paths = [] ∧ (r.folded i p.base).isSome) ∨
       ∃ key suffix, (scopeAt r.fn pos).lookup p.base = some key ∧
         (actual.paths = [⟨.binding key, suffix⟩] ∨
          ∃ base, use.env.targets use.state key = some base ∧ base.paths ≠ [] ∧
            actual.paths = base.paths.map fun q => { q with steps := q.steps ++ suffix })) := by
  obtain ⟨ty, mode, base, below, binding, paths⟩ := (PlaceScope.read_parts (RecordBody.fresh_offsets made) read).2
  unfold RecordBody.atUse at made
  split at made
  · contradiction
  · next st state =>
    cases made
    refine ⟨state, ?_⟩
    dsimp only [RecordBody.places] at binding
    split at binding
    · obtain ⟨v, folded, binding⟩ := Option.bind_eq_some_iff.mp binding
      cases binding
      exact .inl ⟨paths, by simp [folded]⟩
    · next key named =>
      refine .inr ⟨key, below, named, ?_⟩
      obtain ⟨⟨t, m⟩, _, binding⟩ := Option.bind_eq_some_iff.mp binding
      try dsimp only at binding
      split at binding
      · cases binding
        exact .inl paths
      · obtain ⟨a, target, binding⟩ := Option.bind_eq_some_iff.mp binding
        obtain ⟨_, guardOk, binding⟩ := Option.bind_eq_some_iff.mp binding
        cases binding
        refine .inr ⟨base, target, ?_, paths⟩
        intro empty
        simp [empty, guard] at guardOk

/-! ## From a record's written steps to ordered target groups -/

mutual
def offsetPlaces : List PStep → List PlaceW
  | [] => []
  | s :: ss => stepPlaces s ++ offsetPlaces ss

def stepPlaces : PStep → List PlaceW
  | .index a => atomPlaces a
  | .range lo hi => atomPlaces lo ++ atomPlaces hi
  | .referent | .field _ | .payload .. => []

def atomPlaces : AtomW → List PlaceW
  | .lit .. => []
  | .read p | .move p | .borrow p => offsetPlaceReads p

def offsetPlaceReads : PlaceW → List PlaceW
  | ⟨x, ss, site⟩ => offsetPlaces ss ++ [⟨x, ss, site⟩]
end

/-- Each group contributes only the paths of its own place. Its nested
offsets precede it as separate occurrences. -/
def PlaceScope.groups (sc : PlaceScope) (ps : List PlaceW) : Option (List CodePath) :=
  (ps.mapM sc.read).map fun xs => xs.flatMap (·.paths)

/-- Index by occurrence before flattening. A folded constant still has
a position, even though its group contributes no storage path. -/
theorem PlaceScope.groups_positions {sc : PlaceScope} {ps : List PlaceW} {xs : List CodePath}
    (found : sc.groups ps = some xs) :
    ∃ groups : List ActualPlaces, groups.length = ps.length ∧ xs = groups.flatMap (·.paths) ∧
      ∀ (k : Nat) p, ps[k]? = some p → ∃ g, groups[k]? = some g ∧ sc.read p = some g := by
  obtain ⟨groups, mapped, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨len, atIndex⟩ := ordered_mapM mapped
  refine ⟨groups, len, rfl, ?_⟩
  intro k p pos
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp pos
  have inside : k < groups.length := by rw [len]; exact lt
  exact ⟨_, List.getElem?_eq_getElem inside, (atIndex k p pos).trans (List.getElem?_eq_getElem inside)⟩

theorem PlaceScope.groups_append {sc : PlaceScope} {ps qs : List PlaceW} {xs ys : List CodePath}
    (a : sc.groups ps = some xs) (b : sc.groups qs = some ys) :
    sc.groups (ps ++ qs) = some (xs ++ ys) := by
  obtain ⟨us, left, rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨vs, right, rfl⟩ := Option.map_eq_some_iff.mp b
  simp [groups, List.mapM_append, left, right]

mutual
theorem PlaceScope.offsets_groups (sc : PlaceScope) (fresh : sc.FreshOffsets) : ∀ (ss : List PStep) {xs : List CodePath},
    sc.offsets ss = some xs → sc.groups (offsetPlaces ss) = some xs
  | [], _, h => by rw [PlaceScope.offsets] at h; cases h; simp [groups, offsetPlaces]
  | s :: ss, _, h => by
    rw [PlaceScope.offsets] at h
    obtain ⟨_, first, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, rest, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [offsetPlaces]
    exact groups_append (sc.step_groups fresh s first) (sc.offsets_groups fresh ss rest)

theorem PlaceScope.step_groups (sc : PlaceScope) (fresh : sc.FreshOffsets) : ∀ (s : PStep) {xs : List CodePath},
    sc.offsetStep s = some xs → sc.groups (stepPlaces s) = some xs
  | .index a, _, h => by rw [PlaceScope.offsetStep] at h; rw [stepPlaces]; exact sc.atom_groups fresh a h
  | .range lo hi, _, h => by
    rw [PlaceScope.offsetStep] at h
    obtain ⟨_, lower, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, upper, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [stepPlaces]
    exact groups_append (sc.atom_groups fresh lo lower) (sc.atom_groups fresh hi upper)
  | .referent, _, h | .field _, _, h | .payload .., _, h => by
    simp [PlaceScope.offsetStep] at h
    subst h
    simp [groups, stepPlaces]

theorem PlaceScope.atom_groups (sc : PlaceScope) (fresh : sc.FreshOffsets) : ∀ (a : AtomW) {xs : List CodePath},
    sc.offsetReads a = some xs → sc.groups (atomPlaces a) = some xs
  | .lit .., _, h => by rw [PlaceScope.offsetReads] at h; cases h; simp [groups, atomPlaces]
  | .read p, _, h | .move p, _, h | .borrow p, _, h => by
    rw [PlaceScope.offsetReads] at h
    obtain ⟨actual, read, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [atomPlaces]
    exact sc.place_groups fresh p read

theorem PlaceScope.place_groups (sc : PlaceScope) (fresh : sc.FreshOffsets) : ∀ (p : PlaceW) {actual : ActualPlaces},
    sc.read p = some actual → sc.groups (offsetPlaceReads p) = some (actual.offsets ++ actual.paths)
  | ⟨x, ss, site⟩, _, read => by
    rw [offsetPlaceReads]
    exact groups_append (sc.offsets_groups fresh ss (read_parts fresh read).1) (by simp [groups, read])
end

/-- The positions evaluated by a reference argument in the call record. A bare
reference contributes no offsets captured by its earlier formation. -/
def writtenOffsets (formal : BoundaryParam Ty) (a : AtomW) : List PlaceW :=
  if formal.mode != .owned then
    match a with
    | .borrow p => offsetPlaces p.steps
    | _ => []
  else []

def PlaceScope.borrowPaths (sc : PlaceScope) (arg : String × AtomW) : List CodePath :=
  match arg.2 with
  | .borrow p => (sc.read p).toList.flatMap (·.offsets)
  | _ => []

theorem argument_groups {tc : TypeCells Ty} {concrete : Bool} {sc : PlaceScope}
    {formal : BoundaryParam Ty} {a : AtomW} {actual : CallArg × List CodePath}
    (fresh : sc.FreshOffsets) (label : String)
    (made : argumentAt tc concrete sc.read sc.value formal a = some actual) :
    sc.groups (writtenOffsets formal a) = some (sc.borrowPaths (label, a)) := by
  cases a with
  | borrow p =>
    unfold argumentAt at made
    split at made
    · next ref =>
      obtain ⟨base, read, _⟩ := Option.bind_eq_some_iff.mp made
      change sc.read p = some base at read
      rw [writtenOffsets, ite_eq_left ref]
      simpa [PlaceScope.borrowPaths, read] using sc.offsets_groups fresh p.steps (PlaceScope.read_parts fresh read).1
    · obtain ⟨_, _, impossible⟩ := Option.bind_eq_some_iff.mp made
      contradiction
  | _ => simp [writtenOffsets, PlaceScope.borrowPaths, PlaceScope.groups]

private theorem borrow_mode {tc : TypeCells Ty} {concrete : Bool} {sc : PlaceScope}
    {formal : BoundaryParam Ty} {a : AtomW} {actual : CallArg × List CodePath}
    (made : argumentAt tc concrete sc.read sc.value formal a = some actual)
    (p : PlaceW) (borrowed : a = .borrow p) : (formal.mode != .owned) = true := by
  subst a
  unfold argumentAt at made
  split at made
  · assumption
  · obtain ⟨_, _, impossible⟩ := Option.bind_eq_some_iff.mp made
    contradiction

/-- Before any interference verdict, every argument of a successfully read call
contributes the ordered groups of its own positions, under its own number. -/
def CallGroups (sc : PlaceScope) (callee : Boundary Ty RelClause) (c : Modules.CallW)
    (site : CallSite) : Prop :=
    ∃ inputs : List (String × AtomW),
      inputs.length = c.args.length ∧ c.args.length = callee.params.length ∧
      site.borrowOffsets = (Modules.indexed inputs).flatMap (fun (i, a) => (sc.borrowPaths a).map (i, ·)) ∧
      ∀ (i : Nat) formal label a, callee.params[i]? = some formal → c.args[i]? = some (label, a) →
        ∃ actual, inputs[i]? = some actual ∧
          (∀ p, a = .borrow p → (formal.mode != .owned) = true) ∧
          sc.groups (writtenOffsets formal a) = some (sc.borrowPaths actual)

theorem callAt_groups {tc : TypeCells Ty} {concrete : Bool} {sc : PlaceScope}
    {target : String} {callee : Boundary Ty RelClause} {c : Modules.CallW} {site : CallSite}
    (fresh : sc.FreshOffsets) (made : callAt tc concrete target callee c sc.read sc.value = some site) :
    site.callee = target ∧ CallGroups sc callee c site := by
  unfold callAt at made
  obtain ⟨_, check, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨inputs, mapped, made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  have count : c.args.length = callee.params.length := by
    unfold guard at check
    split at check
    · next eq => exact beq_iff_eq.mp eq
    · contradiction
  obtain ⟨len, atIndex⟩ := ordered_mapM mapped
  refine ⟨rfl, c.args, rfl, count, ?_, ?_⟩
  · apply congrArg (fun f : Nat × String × AtomW → List (Nat × CodePath) =>
      (Modules.indexed c.args).flatMap f)
    funext ⟨i, label, a⟩
    cases a <;> rfl
  intro i formal label a hp ha
  obtain ⟨bp, ep⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨bound, ea⟩ := List.getElem?_eq_some_iff.mp ha
  have h := atIndex i (formal, label, a) (by
    rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip, ep, ea])
  have inside : i < inputs.length := by simpa [len, count] using bound
  rw [List.getElem?_eq_getElem inside] at h
  exact ⟨_, ha, borrow_mode (sc := sc) h, argument_groups fresh label h⟩

private theorem filtered_position {α β : Type} {f : α → Option β} {xs : List α}
    {n : Nat} {y : β} (hit : (xs.filterMap f)[n]? = some y) :
    ∃ k : Nat, ∃ x, xs[k]? = some x ∧ f x = some y ∧ n = ((xs.take k).filterMap f).length := by
  induction xs generalizing n with
  | nil => simp at hit
  | cons a xs ih =>
    rw [List.filterMap_cons] at hit
    cases h : f a with
    | none =>
      rw [h] at hit
      obtain ⟨k, x, atK, same, pos⟩ := ih hit
      exact ⟨k+1, x, atK, same, by simp [h, pos]⟩
    | some b =>
      rw [h] at hit
      cases n with
      | zero =>
        change some b = some y at hit
        exact ⟨0, a, rfl, h.trans hit, by simp⟩
      | succ n =>
        obtain ⟨k, x, atK, same, pos⟩ := ih (n := n) hit
        exact ⟨k+1, x, atK, same, by simp [h, pos]⟩

/-- Count the retained calls before this occurrence. Equal calls at
different indices cannot exchange places in this correspondence. -/
theorem RecordBody.boundary_origin {r : RecordBody} {i : Nat} {stmt : Modules.StmtW}
    {calls : List Modules.CallW} {c : Modules.CallW} {n : Nat}
    (selected : r.boundaryCalls i stmt = some calls) (hit : calls[n]? = some c) :
    ∃ (k : Nat) (kinds : List CallKind), stmt.calls.mapM (r.callKind i) = some kinds ∧
      stmt.calls[k]? = some c ∧ r.callKind i c = some .boundary ∧
      n = (((stmt.calls.zip kinds).take k).filterMap fun (call, kind) =>
        if kind == .boundary then some call else none).length := by
  unfold RecordBody.boundaryCalls at selected
  obtain ⟨kinds, mapped, selected⟩ := Option.bind_eq_some_iff.mp selected
  cases selected
  obtain ⟨k, ⟨call, kind⟩, atIndex, kept, pos⟩ := filtered_position hit
  obtain ⟨original, classified⟩ := List.getElem?_zip_eq_some.mp atIndex
  have found := (ordered_mapM mapped).2 k call original
  cases kind <;> try contradiction
  cases kept
  exact ⟨k, kinds, mapped, original, found.trans classified, pos⟩

/-- The ordinal among written calls skips plain return items. -/
def itemCalls : Modules.ExprW → List Modules.CallW
  | .call c => [c]
  | _ => []

theorem return_call_position {stmt : Modules.StmtW} {es : List Modules.ExprW}
    {k : Nat} {c : Modules.CallW} (ret : stmt.kind = .ret es) (hit : stmt.calls[k]? = some c) :
    ∃ i : Nat, es[i]? = some (.call c) ∧ k = ((es.take i).flatMap itemCalls).length := by
  unfold Modules.StmtW.calls at hit
  rw [ret] at hit
  change (es.flatMap itemCalls)[k]? = some c at hit
  rw [List.flatMap_def] at hit
  obtain ⟨i, j, group, atGroup, inside, pos⟩ := flatten_position (es.map itemCalls) hit
  rw [List.getElem?_map] at atGroup
  obtain ⟨e, atItem, rfl⟩ := Option.map_eq_some_iff.mp atGroup
  cases e <;> cases j <;> try contradiction
  cases inside
  exact ⟨i, atItem, by simpa [List.flatMap_def, List.map_take] using pos⟩

/-- Every reading retained by the source reader comes from a successful
function reading with the points, inputs and signatures of that same program. -/
theorem reading_origin {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    {name : String} {body : FunctionReading}
    (read : readCallsChecked b o sites = .ok calls) (mem : (name, body) ∈ calls.readings) :
    readPointsChecked b o sites = .ok calls.points ∧
      ∃ f ∈ b.source.fns, f.name = name ∧
        let I := chapterInput b o calls.points.code.base.params
        (readFunction calls.points b o I (calls.points.inputs b o I) (functionsOf b o (fun _ => none)) f).map Subtype.val =
          some body := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error e => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    refine ⟨rfl, ?_⟩
    obtain ⟨result, atFunction, kept⟩ := List.mem_filterMap.mp mem
    obtain ⟨f, source, rfl⟩ := List.mem_map.mp atFunction
    dsimp only at kept
    obtain ⟨value, someValue, pair⟩ := Option.map_eq_some_iff.mp kept
    obtain ⟨keyEq, valueEq⟩ := Prod.mk.inj pair
    exact ⟨f, source, keyEq, Option.map_eq_some_iff.mpr ⟨value, someValue, valueEq⟩⟩

/-- Starts and tail transfers retain the same argument groups as ordinary calls.
Use the boundary and the occurrence's place reader that produced the node. -/
theorem RecordBody.callNode_groups {r : RecordBody} {ps : Points} {o : Outer}
    {prog : Prog Ty RelClause} {I : ChapterInput} {flow : ReferenceFacts}
    {pt : SourcePt} {i : Nat} {stmt : Modules.StmtW} {tree : Tree} {c : Modules.CallW}
    {use : CallUse} {node : NodeView Ty} {site : CallSite}
    (fresh : use.places.FreshOffsets)
    (made : r.callNode ps o prog I flow pt i stmt tree c use = some node)
    (atSite : node.callSite? = some site) :
    ∃ callee, callTarget r.built o r.caller.inst c = some site.callee ∧
      boundaryOf prog site.callee = some callee ∧ CallGroups use.places callee c site := by
  unfold RecordBody.callNode at made
  obtain ⟨target, resolved, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨callee, boundary, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨raw, read, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨⟨tail, sole, direct⟩, _, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨same, groups⟩ := callAt_groups fresh read
  rw [← same] at resolved boundary
  try dsimp only at made
  split at made
  · obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    cases made
    cases atSite
    exact ⟨callee, resolved, boundary, groups⟩
  · cases made
    cases atSite
    exact ⟨callee, resolved, boundary, groups⟩

end Kernel.ReadProgram

namespace Kernel.ReadRecords

open Modules (AtomW CallW)
open DescribeProof.RootTypes (args_found fieldinit_parts)

/-- Encode the written label as the record format does, without consulting
a formal parameter. Keep the actual syntax node for the atom reader. -/
def recordOperand (w : Where) (arg : Option String × Tree) : Option (String × AtomW) :=
  (readAtom w arg.2).1.map (arg.1.getD "", ·)

private theorem unnamed_records (w : Where) (xs : List Tree)
    (all : ∀ a ∈ xs, Good a ∧ a.prod = "atom") :
    (xs.map fun a => (none, a)).mapM (recordOperand w) =
      some (gather (fun a => let r := readAtom w a; (r.1.map ("", ·), r.2)) xs).1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨good, isAtom⟩ := all a List.mem_cons_self
    obtain ⟨v, found, _⟩ := readAtom_ok (w := w) good isAtom
    have tail := ih fun x h => all x (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.mapM_cons, tail]
    simp [recordOperand, gather, found]

private def fieldOperand (f : Tree) : Option (Option String × Tree) :=
  match f.kids with
  | [.leaf n, _, a] => some (some n.text, a)
  | _ => none

private theorem named_records (w : Where) (xs : List Tree)
    (all : ∀ f ∈ xs, Good f ∧ f.prod = "fieldinit") :
    (xs.filterMap fieldOperand).mapM (recordOperand w) = some (gather (readInit w) xs).1 := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    have tail := ih fun x h => all x (List.mem_cons_of_mem _ h)
    obtain ⟨good, isField⟩ := all f List.mem_cons_self
    cases f with
    | leaf _ => exact absurd isField (by change "" ≠ "fieldinit"; decide)
    | node q ks =>
      change q = "fieldinit" at isField
      subst q
      obtain ⟨n, c, a, rfl, ident⟩ := fieldinit_parts (ks := ks) good.derived
      let field := Tree.node "fieldinit" [.leaf n, .leaf c, .node "atom" a]
      have atom : child? field "atom" = some (.node "atom" a) := rfl
      have label : leaf? field .ident = some n := by
        simp [field, leaf?, leaves, Tree.kids, ident]
      obtain ⟨v, found, _⟩ := readAtom_ok (w := w) (good.child atom).good rfl
      have init : (readInit w field).1 = some (n.text, v) := by
        simp [readInit, atom, label, found]
      change (List.filterMap fieldOperand (field :: xs)).mapM _ = some (gather _ (field :: xs)).1
      have one : fieldOperand field = some (some n.text, .node "atom" a) := rfl
      rw [List.filterMap_cons, one]
      change ((some n.text, Tree.node "atom" a) :: xs.filterMap fieldOperand).mapM _ = _
      rw [List.mapM_cons, tail]
      simp [recordOperand, gather, found, init]

/-- On a derivation the row reader and the record reader take the same
arguments. In particular neither filterMap in the two readers drops one. -/
theorem arguments_ordered (w : Where) {ck : List Tree} (good : Good (.node "call" ck)) :
    (callArgs ck).mapM (recordOperand w) = some (readArguments w (.node "call" ck)).1 := by
  unfold readArguments
  cases atoms : child? (.node "call" ck) "atom_list" with
  | some l =>
    have fl := good.child atoms
    have isList := fl.prod
    have found := args_found (ck := ck) good.derived (k := l) fl.mem
      (by rw [isList]; decide)
    have all : ∀ a ∈ children l "atom", Good a ∧ a.prod = "atom" := fun _ h =>
      ⟨(fl.good.childIn h).good, (fl.good.childIn h).prod⟩
    cases l with
    | leaf => exact absurd isList (by change "" ≠ "atom_list"; decide)
    | node q ks =>
      change q = "atom_list" at isList
      subst q
      unfold callArgs
      rw [found]
      exact unnamed_records w _ all
  | none =>
    cases fields : child? (.node "call" ck) "fieldinit_list" with
    | some l =>
      have fl := good.child fields
      have isList := fl.prod
      have found := args_found (ck := ck) good.derived (k := l) fl.mem
        (by rw [isList]; decide)
      have all : ∀ a ∈ children l "fieldinit", Good a ∧ a.prod = "fieldinit" := fun _ h =>
        ⟨(fl.good.childIn h).good, (fl.good.childIn h).prod⟩
      cases l with
      | leaf => exact absurd isList (by change "" ≠ "fieldinit_list"; decide)
      | node q ks =>
        change q = "fieldinit_list" at isList
        subst q
        unfold callArgs
        rw [found]
        exact named_records w _ all
    | none =>
      have empty : ck.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") = none := by
        apply List.find?_eq_none.mpr
        intro t ht
        unfold child? at atoms fields
        have a := List.find?_eq_none.mp atoms t ht
        have b := List.find?_eq_none.mp fields t ht
        simp [a, b]
      unfold callArgs
      rw [empty]
      rfl

/-- The full original argument list, with both directions of the
positional correspondence fixed before any call judgment. -/
theorem call_arguments_at {w : Where} {ck : List Tree} {c : CallW}
    (good : ReadRecords.Good (.node "call" ck)) (read : (readCall w (.node "call" ck)).1 = some c) :
    (∃ head, ck.find? (·.prod == "callee") = some head) ∧
    c.site = nodeSpan w.file (.node "call" ck) ∧ c.args.length = (callArgs ck).length ∧
      ∀ (i : Nat) arg, (callArgs ck)[i]? = some arg → recordOperand w arg = c.args[i]? := by
  unfold readCall at read
  dsimp only at read
  cases child : child? (.node "call" ck) "callee" with
  | none =>
    rw [child] at read
    split at read <;> first | contradiction | cases read
  | some k =>
    rw [child] at read
    split at read
    · cases read
      exact ⟨⟨k, child⟩, rfl, ordered_mapM (arguments_ordered w good)⟩
    · cases read

end Kernel.ReadRecords

namespace Kernel.ReadProgram

open ReadRecords

/-- Only the declaration at the callee path enters the local GRAM-8
judgment. Other context fields are not consulted by the call case. -/
def functionContext (head : Tree) (names : List String) : Context :=
  { declared := fun p => if p == calleePath (head.tokens.length * 4 + 8) head then
        some (.function names) else none
    classOf := fun _ => .other, constOf := fun _ => none, integerBound := fun _ => false
    delivery := fun _ => "" }

/-- A missing child or a failed declaration lookup has no verdict. -/
def functionNamesAt (kids : List Tree) (decl : Option (List String)) : Option (List String) := do
  let names ← decl
  let head ← kids.find? (·.prod == "callee")
  return namesFailures (functionContext head names) (.node "call" kids)

theorem functionNamesAt_iff {ck : List Tree} {head : Tree}
    (child : ck.find? (·.prod == "callee") = some head) (names : List String) :
    functionNamesAt ck (some names) = some [] ↔ (callArgs ck).map Prod.fst = names.map some := by
  have decl : (functionContext head names).declared (calleePath (head.tokens.length * 4 + 8) head) =
      some (.function names) := by simp [functionContext]
  unfold functionNamesAt
  rw [child]
  change some (namesFailures (functionContext head names) (.node "call" ck)) = some [] ↔ _
  rw [Option.some.injEq]
  exact function_names_iff child decl

/-- The declaration of the actual node supplies the comparison, even when
the written arguments do not pass it. All operand groups remain available. -/
theorem RecordBody.callNode_arguments {r : RecordBody} {ps : Points} {o : Outer}
    {prog : Prog Ty RelClause} {I : ChapterInput} {flow : ReferenceFacts}
    {pt : SourcePt} {i : Nat} {stmt : Modules.StmtW} {tree : Tree} {c : Modules.CallW}
    {use : CallUse} {node : NodeView Ty} {site : CallSite} {w : Where} {ck : List Tree}
    (good : ReadRecords.Good (.node "call" ck)) (read : (readCall w (.node "call" ck)).1 = some c)
    (fresh : use.places.FreshOffsets)
    (made : r.callNode ps o prog I flow pt i stmt tree c use = some node)
    (atSite : node.callSite? = some site) :
    ∃ callee, callTarget r.built o r.caller.inst c = some site.callee ∧
      boundaryOf prog site.callee = some callee ∧ CallGroups use.places callee c site ∧
      c.site = nodeSpan w.file (.node "call" ck) ∧ (callArgs ck).length = callee.params.length ∧
      (∀ (k : Nat) arg, (callArgs ck)[k]? = some arg → recordOperand w arg = c.args[k]?) ∧
      (functionNamesAt ck (some (callee.params.map (·.name))) = some [] ↔
        (callArgs ck).map Prod.fst = (callee.params.map (·.name)).map some) := by
  obtain ⟨callee, resolved, boundary, groups⟩ := r.callNode_groups fresh made atSite
  obtain ⟨⟨_, child⟩, span, len, args⟩ := call_arguments_at good read
  have count := (Exists.choose_spec groups).2.1
  exact ⟨callee, resolved, boundary, groups, span, len.symm.trans count, args,
    functionNamesAt_iff child _⟩

/-- A held call restores the operand at its own position, retaining its
written label even when that label disagrees with the declaration. -/
theorem restored_argument {m : PartMove} (atoms : DescribeProof.RootTypes.HeldAtoms m.held)
    {ck : List Tree} {i : Nat} {label : Option String} {a : Tree}
    (atRow : (callArgs ck)[i]? = some (label, a)) :
    (callArgs (ck.map m.written))[i]? = some (label, m.written a) := by
  rw [DescribeProof.args_back atoms, List.getElem?_map, atRow]
  rfl

end Kernel.ReadProgram
