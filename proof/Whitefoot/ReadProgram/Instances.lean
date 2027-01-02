module

public import Whitefoot.Chapter6
public import Whitefoot.ReadRecords.InstanceNames
public import Whitefoot.ReadRecords.Program

/-!
# The functions a program is judged and run by (FN-2, FN-6, MOD-8)

The machine runs one function for each concrete instance [FN-6]. A module's
verdict covers its whole bodies, whether an entry reaches them or not [MOD-8],
so the instances here are those that the entry reaches and those that any
function of the bound unit without generic parameters reaches. One walk gives
them, so the chapters that judge a function and the rows that run it speak of
one list.

A generic function has a body for each instance of it here. No chapter judges
its body as written from these data (`uninstantiated` names those of which
there is no instance at all).
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (DeclRef Inst Site FileId ModId DeclView)
open ReadRecords (Unread Form)

/-- What the readers of this directory take from other parts: the parameters
of chapters 5 and 6, how far the walk of the calls is followed, and the
function the build selects as the entry of a module program. The build may
select one the graph does not name [MOD-9]; a source bundle's entry is its
`main` whatever stands here [PROG-3]. -/
structure Given where
  modules : Modules.Params
  types : L3Params
  fuel : Nat
  entry : Option DeclRef := none

/-- The program with the results of chapter 6 in its records. -/
def typedProgram (g : Given) (src : SourceProgram) : Modules.Program :=
  (ReadRecords.readProgram src).typed g.modules g.types

/-- The functions of the bound unit that have a body in the source, each with
its record. -/
def unitFunctions (p : Modules.Program) : List (DeclRef × FileId × DeclView) :=
  match Modules.boundUnit p with
  | .ok u => u.modules.flatMap fun m => (p.implRecords m).flatMap fun f =>
      ((p.view f).decls.filter fun d => d.kind == .func && d.body).map fun d => (.decl m d.name, f, d)
  | _ => []

/-- Check the actual build selection before filtering generic bodies.
An absent selection and a rejected signature have different reports. -/
def signatureReports (g : Given) (p : Modules.Program) : List (Modules.Stage × Modules.Rejection) :=
  Modules.entrySignatureReports g.modules p g.entry

/-- The function the execution starts at: a bundle's `main`, or the function
the build selects in a module program [PROG-3, MOD-9]. It is an ordinary
function of the bound unit with a body and without generic parameters, and
nothing starts where the build selects none that is. -/
def entryOf (g : Given) (p : Modules.Program) : Option DeclRef :=
  let chosen : Option DeclRef := match p.main with
    | .bundle _ => some (.decl ⟨p.ownRoot, []⟩ "main")
    | .graph _ => g.entry
  chosen.filter fun r => (unitFunctions p).any fun (s, _, d) => s == r && !d.generic

/-- The reference retained for the root instance has been submitted
to signature closure, even when the graph has no entry for it. -/
theorem entryOf_candidate {g : Given} {p : Modules.Program} {r : DeclRef}
    (h : entryOf g p = some r) : r ∈ Modules.entryCandidates p g.entry := by
  unfold entryOf at h
  have chosen := (Option.filter_eq_some_iff.mp h).1
  cases main : p.main with
  | bundle records =>
    simp only [main, Option.some.injEq] at chosen
    rw [← chosen]
    simp [Modules.entryCandidates, Modules.namedEntries, Modules.entryFunction, main]
  | graph root =>
    simp only [main] at chosen
    simp only [Modules.entryCandidates, main, List.mem_append]
    by_cases member : r ∈ (Modules.namedEntries p).map (Modules.entryFunction p.ownRoot)
    · exact .inl member
    · apply Or.inr
      apply List.mem_filter.mpr
      exact ⟨by simp [chosen], by simp [member]⟩

/-- Where the walk of the calls starts: the entry, and each function of the
bound unit that takes no argument in `<…>`. -/
def roots (g : Given) (p : Modules.Program) : List Inst :=
  Modules.dedup (((entryOf g p).toList ++ ((unitFunctions p).filter (!·.2.2.generic)).map (·.1)).map fun r => ⟨r, [], []⟩)

/-- The walk of the calls from every root at once, and whether it ended. -/
def walk (g : Given) (p : Modules.Program) : List (Inst × Option Nat) × Bool :=
  Modules.closureLoop g.modules p g.fuel (List.range (roots g p).length) ((roots g p).map (·, none))

/-- The instances of a typed program, the entry first. -/
def instancesOf (g : Given) (p : Modules.Program) : List Inst := (walk g p).1.map (·.1)

/-- The instances the program is judged and run by. -/
def unitInstances (g : Given) (src : SourceProgram) : List Inst := instancesOf g (typedProgram g src)

/-- The functions of the bound unit with a body of which no instance is among
some, each a generic one. -/
def withoutInstance (p : Modules.Program) (is : List Inst) : List DeclRef :=
  ((unitFunctions p).map (·.1)).filter fun r => !is.any (·.fn == r)

/-- The generic functions of the bound unit that no instance is of. Nothing
judges them here, and none is an unread form: a program that selects a library
module with such a function would otherwise get no verdict. -/
def uninstantiated (g : Given) (src : SourceProgram) : List DeclRef :=
  withoutInstance (typedProgram g src) (unitInstances g src)

/-- Where a program says which function starts: its graph, or its bundle's
first record. -/
def programSite (p : Modules.Program) : Site :=
  match p.main with
  | .bundle fs => { file := fs.head?.getD default }
  | .graph r => { file := (r, ReadRecords.graphName) }

/-- What the walk leaves unread: each root whose own walk does not end within
the fuel, or the first where only the walk of them all does not; and the
program, where nothing starts it. -/
def unreadWalk (g : Given) (p : Modules.Program) : List Unread :=
  let unfinished := if (walk g p).2 then [] else
    match (roots g p).filter fun i => !Modules.closureEnds g.modules g.fuel p i.fn with
    | [] => (roots g p).take 1
    | rs => rs
  unfinished.map (fun i => { site := Modules.declSite p i.fn, form := .unfinishedWalk }) ++
    if (entryOf g p).isSome then [] else [{ site := programSite p, form := .unselectedEntry }]

end Kernel.ReadProgram
