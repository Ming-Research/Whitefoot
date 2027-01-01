module

public import Whitefoot.ReadProgram.StandardInterfaces
public import Whitefoot.ReadRecords.Graphs
public import Whitefoot.ReadRecords.Items
public import Whitefoot.Safety
public import Whitefoot.TypeProof.SourceFormat

/-!
# The program a build's input gives (PROG-1, PROG-2, MOD-2)

`readProgram` reads each record from its bytes. A record that does not derive
gives nothing here, and its own judgment refuses it.
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (FileId ModId)

/-- Cache the syntax of the standard interfaces by exact byte identity.
The cache knows nothing about the identity or authority of a module. -/
def interfaceTrees (names : List String) : List (Bytes × Thunk (Option Tree)) :=
  names.filterMap fun name => do
    let (face,_) ← ReadProgram.hostInterface [name]
    let bs := bytesOf face
    return (bs, Thunk.mk fun _ => treeOf .source bs)

def cachedTree (table : List (Bytes × Thunk (Option Tree))) (kind : RecordKind) (bs : Bytes) : Option Tree :=
  match kind with
  | .source => match (table.find? (·.1 == bs)).map (·.2) with
    | some t => t.get
    | none => treeOf .source bs
  | _ => treeOf kind bs

private theorem cached_eq (names : List String) : treeOf = cachedTree (interfaceTrees names) := by
  funext kind bs
  unfold cachedTree
  cases kind <;> try rfl
  dsimp only
  split
  · rename_i t h
    have mem := EntryStart.mem_of_lookup (l := interfaceTrees names) (k := bs) h
    unfold interfaceTrees at mem
    obtain ⟨n,_,hit⟩ := List.mem_filterMap.mp mem
    cases e : ReadProgram.hostInterface [n] with
    | none => simp [e] at hit
    | some pair =>
      rcases pair with ⟨face,deps⟩
      simp [e] at hit
      obtain ⟨rfl,rfl⟩ := hit
      rfl
  · rfl

def standardTable := interfaceTrees ["time","io","text","fs","net","process"]
def standardTrees := cachedTree standardTable

@[csimp] theorem treeOf_cached : treeOf = standardTrees := cached_eq _

/-- The records of one kind that derive, with their trees. -/
def treesOf (src : SourceProgram) (kind : RecordKind) : List (FileId × Tree) :=
  src.records.filterMap fun (f, k, bs) => if k == kind then (treeOf k bs).map (f, ·) else none

/-- The name of a graph record's file [MOD-1]. -/
def graphName : String := "modules.wfg"

/-- The program without its source records: what decides the modules and the
files each has. -/
def frameOf (src : SourceProgram) : Modules.Program :=
  { host := src.host, stdRoot := src.stdRoot, main := src.main, records := [],
    graphs := (treesOf src .graph).filterMap fun (f, t) =>
      if f.2 == graphName then some (f.1, readGraph f t) else none }

/-- The modules a program registers. -/
def modulesOf (p : Modules.Program) : List ModId :=
  (⟨p.ownRoot, []⟩ :: p.graphs.flatMap fun (d, g) => (Modules.registeredIn g).map (⟨d, ·⟩)).filter p.isRegistered

/-- The files the build names as records: a bundle's own and the host's. -/
def named (src : SourceProgram) (f : FileId) : Bool :=
  src.host.files.contains f ||
    match src.main with
    | .bundle rs => rs.contains f
    | .graph _ => false

/-- Whether a file's record belongs to the program. A file at the place of a
module's interface is that interface alone, so it belongs only when it is
one of that module's records: a bundle has implementation records only, even
where the host has a `module.wfm` in the same directory [MOD-2]. -/
def belongs (src : SourceProgram) (p : Modules.Program) (f : FileId) : Bool :=
  named src f && (modulesOf p).all fun n => n.interfaceFile != f || (p.recordsOf n).contains f

/-- The program as chapter 5 reads it, from the bytes of its records. -/
def readProgram (src : SourceProgram) : Modules.Program :=
  let p := frameOf src
  { p with records := L3.SourceRecord.projectRecords readItem ((treesOf src .source).filter fun a => belongs src p a.1) }

/-! ## What the program leaves unread -/

/-- What one file of the bound unit leaves unread, `read` giving that of its
tree. The unit's files each have one record, and an input that gives none or
several is not the input of a build. A record that does not derive is
refused by its own judgment and leaves nothing here. -/
def unreadFile (src : SourceProgram) (kind : RecordKind) (f : FileId) (read : Tree → List Unread) : List Unread :=
  let whole : Modules.Site := ⟨f, 0, 0⟩
  match src.records.filter fun r => r.1 == f && r.2.1 == kind with
  | [] => [{ site := whole, form := .missingRecord }]
  | [r] => ((treeOf kind r.2.2).map read).getD []
  | _ => [{ site := whole, form := .repeatedRecord }]

/-- The graph records a bound unit reads: those of the packages it walks, and
the standard library's when it selects a module of it. -/
def graphFiles (src : SourceProgram) (u : Modules.BoundUnit) : List FileId :=
  let walked := match src.main with
    | .bundle _ => []
    | .graph _ => u.walk.order
  let std := if (u.modules.any (·.pkg == src.stdRoot)) && !walked.contains src.stdRoot then [src.stdRoot] else []
  (walked ++ std).map (·, graphName)

/-- Every form of the bound unit that `readProgram` does not hold. Acceptance
requires a bound unit and an empty list. `rejectedProgram` selects the forms
the specification rejects. Only records of selected modules contribute. -/
def unreadProgram (src : SourceProgram) : List Unread :=
  let p := readProgram src
  match Modules.boundUnit p with
  | .ok u =>
    ((graphFiles src u).flatMap fun f => unreadFile src .graph f (unreadGraph f)) ++
    u.recordOrder.flatMap fun f =>
      if belongs src (frameOf src) f then unreadFile src .source f fun t => t.kids.flatMap (unreadIn f)
      else [{ site := ⟨f, 0, 0⟩, form := .missingRecord }]
  | _ => []

/-- The rejections among what the readers met, each with its rule. A verdict
composed from the records rejects a program with one, whatever else is
unread. -/
def rejectedProgram (src : SourceProgram) : List (String × Modules.Site) :=
  (unreadProgram src).filterMap fun u => u.form.rule?.map (·, u.site)

end Kernel.ReadRecords
