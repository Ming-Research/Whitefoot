module

public import Whitefoot.ReadProgram.Functions
public import Whitefoot.ReadProgram.InstancesProof

/-! The certificate inventory is independent of the choice to overlap a site. -/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (DeclRef Inst Site FileId DeclView)
open ReadRecords (Unread)

/-- A written body with no instance has no expanded offsets. Keep its declaration
identity even if two modules use the same function name. -/
structure Apart where
  loop : CertifiedAt
  origin : Option (Option Inst × Site)
  generic : Option DeclRef := none

def expandedApart (g : Given) (p : SourceProgram) (l : CertifiedAt) : Apart :=
  { loop := l, origin := do
      let n ← l.clause
      originOf g p (← startOf n) (← n.tokens.getLast?).stop }

/-- Read the original body without creating a phantom instance. -/
def genericApart (r : DeclRef) (file : FileId) (tree : Tree) : List Apart :=
  (certifiedOf { aliases := [], fns := [readFn tree] }).map fun l =>
    { loop := l, generic := some r, origin := l.clause.map fun n => (none, ReadRecords.nodeSpan file n) }

def writtenApart (g : Given) (p : SourceProgram) : List Apart × List Unread :=
  let trees := (partsOf g p).trees
  let missing := uninstantiated g p
  let rows := (unitFunctions (typedProgram g p)).map fun (r, file, d) =>
    if missing.contains r then
      match declarationNode trees file d with
      | some n => (genericApart r file n, [])
      | none => ([], [({ site := d.site, form := .unbuiltDeclaration } : Unread)])
    else ([], [])
  (rows.flatMap Prod.fst, rows.flatMap Prod.snd)

def allApart (g : Given) (p : SourceProgram) : List Apart :=
  (certifiedOf (builtOf g p).source).map (expandedApart g p) ++ (writtenApart g p).1

def hasInvariant (f : SourceFn) : Bool :=
  (statementsOf f).any fun (_, n) =>
    n.stmt.prod == "invariant_stmt" || n.stmt.kids.any (·.prod == "header_invariant")

/-- An uninstantiated body needs the symbolic generic judgment. Its source
positions are known even though it has no closed state to judge here. -/
def Apart.read (a : Apart) (prm : RowParams) (src : Source) :
    Option (CertifiedAt × CertifiedLoop SitePlace) := do
  guard (a.generic.isNone && a.origin.isSome && !hasInvariant a.loop.f)
  guard (a.loop.verdict prm src != .unread)
  let l := a.loop.alone prm src
  return (l, ← l.view prm src)

structure Certificates where
  entries : List (CertifiedAt × CertifiedLoop SitePlace)
  unread : List Unread

def certificates (g : Given) (p : SourceProgram) (prm : RowParams) : Certificates :=
  let src := (builtOf g p).source
  let found := (allApart g p).map fun a => (a, a.read prm src)
  { entries := found.filterMap Prod.snd
    unread := (writtenApart g p).2 ++ found.filterMap fun (a, result) =>
      if result.isSome && !concreteOf g p a.loop.f.name then none else
        some { site := (a.origin.map Prod.snd).getD (programSite (typedProgram g p)), form := .unreadClause } }

theorem writtenLoop {src : Source} {f : SourceFn} {pos : SPos} (hf : f ∈ src.fns)
    (hp : pos ∈ fnPositions f) (clause : (CertifiedAt.clause { f, loop := pos }).isSome = true) :
    ({ f, loop := pos } : CertifiedAt) ∈ certifiedOf src := by
  exact List.mem_flatMap.mpr ⟨f, hf, List.mem_filterMap.mpr ⟨pos, hp, ite_eq_left clause⟩⟩

theorem genericListed {g : Given} {p : SourceProgram} {r : DeclRef} {file : FileId} {d : DeclView}
    (fn : (r, file, d) ∈ unitFunctions (typedProgram g p))
    (missing : r ∈ uninstantiated g p) {tree : Tree}
    (found : declarationNode (partsOf g p).trees file d = some tree)
    {pos : SPos} (hp : pos ∈ fnPositions (readFn tree))
    (clause : (CertifiedAt.clause { f := readFn tree, loop := pos }).isSome = true) :
    ∃ a ∈ allApart g p, a.generic = some r ∧ a.loop.loop = pos ∧ a.loop.f = readFn tree := by
  let l : CertifiedAt := { f := readFn tree, loop := pos }
  let a : Apart := { loop := l, generic := some r, origin := l.clause.map fun n => (none, ReadRecords.nodeSpan file n) }
  refine ⟨a, List.mem_append_right _ ?_, rfl, rfl, rfl⟩
  unfold writtenApart
  dsimp only
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨(r,file,d), fn, rfl⟩, ?_⟩
  simp only [List.contains_iff_mem.mpr missing, ↓reduceIte, found]
  exact List.mem_map.mpr ⟨l, writtenLoop List.mem_cons_self hp clause, rfl⟩

theorem expandedListed {g : Given} {p : SourceProgram} {f : SourceFn} {pos : SPos}
    (hf : f ∈ (builtOf g p).source.fns) (hp : pos ∈ fnPositions f)
    (clause : (CertifiedAt.clause { f, loop := pos }).isSome = true) :
    expandedApart g p { f, loop := pos } ∈ allApart g p :=
  List.mem_append_left _ (List.mem_map_of_mem (writtenLoop hf hp clause))

theorem readOrUnread {g : Given} {p : SourceProgram} {prm : RowParams} {a : Apart}
    (mem : a ∈ allApart g p) :
    (∃ e ∈ (certificates g p prm).entries, a.read prm (builtOf g p).source = some e) ∨
    (a.read prm (builtOf g p).source = none ∧
      ({ site := (a.origin.map Prod.snd).getD (programSite (typedProgram g p)), form := .unreadClause } :
        Unread) ∈ (certificates g p prm).unread) := by
  have row := List.mem_map_of_mem (f := fun a : Apart => (a, a.read prm (builtOf g p).source)) mem
  cases h : a.read prm (builtOf g p).source with
  | some e => exact .inl ⟨e, List.mem_filterMap.mpr ⟨_, row, h⟩, rfl⟩
  | none =>
    refine .inr ⟨rfl, List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, row, ?_⟩)⟩
    simp only [h, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Even when the concrete check succeeds the written judgment is owed. -/
theorem concreteUnread {g : Given} {p : SourceProgram} {a : Apart}
    (mem : a ∈ allApart g p) (concrete : concreteOf g p a.loop.f.name = true) (prm : RowParams) :
    ({ site := (a.origin.map Prod.snd).getD (programSite (typedProgram g p)), form := .unreadClause } :
        Unread) ∈ (certificates g p prm).unread := by
  have row := List.mem_map_of_mem (f := fun a : Apart => (a, a.read prm (builtOf g p).source)) mem
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, row, by simp [concrete]⟩)

theorem invariantUnread {a : Apart} (h : hasInvariant a.loop.f = true) (prm : RowParams) (src : Source) :
    a.read prm src = none := by
  simp [Apart.read, h, guard]

/-- For each declaration use the program's instance set. If no instance
exists, each clause must be accounted for in the untranslated body. -/
theorem declarationCovered {g : Given} {p : SourceProgram} {r : DeclRef}
    {file : FileId} {d : DeclView} (fn : (r, file, d) ∈ unitFunctions (typedProgram g p)) :
    (∃ i ∈ unitInstances g p, i.fn = r) ∨
    (d.generic = true ∧ r ∈ uninstantiated g p ∧
      match declarationNode (partsOf g p).trees file d with
      | none => ({site := d.site, form := .unbuiltDeclaration} : ReadRecords.Unread) ∈ (writtenApart g p).2
      | some tree => ∀ pos ∈ fnPositions (readFn tree),
        (CertifiedAt.clause {f := readFn tree, loop := pos}).isSome = true →
        ∃ a ∈ allApart g p, a.generic = some r ∧ a.loop.loop = pos ∧ a.loop.f = readFn tree) := by
  rcases functions_covered (g := g) fn with instanceFound | ⟨generic, missing⟩
  · exact .inl instanceFound
  have miss : r ∈ uninstantiated g p := missing
  refine .inr ⟨generic, miss, ?_⟩
  cases found : declarationNode (partsOf g p).trees file d with
  | some tree => exact fun _ hp clause => genericListed fn miss found hp clause
  | none =>
    unfold writtenApart
    dsimp only
    refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨(r,file,d), fn, rfl⟩, ?_⟩
    simp [miss, found]

theorem certifiedOnComplete {g : Given} {p : SourceProgram} {prm : RowParams} {a : Apart}
    (complete : (certificates g p prm).unread = []) (mem : a ∈ allApart g p) :
    ∃ e ∈ (certificates g p prm).entries, a.read prm (builtOf g p).source = some e ∧
      e.2 ∈ (certificates g p prm).entries.map Prod.snd := by
  rcases readOrUnread (prm := prm) mem with ⟨e, he, ok⟩ | ⟨_, fail⟩
  · exact ⟨e, he, ok, List.mem_map_of_mem he⟩
  · simp [complete] at fail

end Kernel.ReadProgram
