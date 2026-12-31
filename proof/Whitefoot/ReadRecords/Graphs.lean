module

public import Whitefoot.ReadRecords.Values
public import Whitefoot.Front
public import Whitefoot.Modules.Graph

/-!
# Graph records (GRAM-2, MOD-1)
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (FileId EntryDecl GraphRecord)

/-- The tree of a record's bytes, when they derive. -/
def treeOf (kind : RecordKind) (bs : Bytes) : Option Tree :=
  match judgeRecord kind bs with
  | .derived t _ => some t
  | _ => none

/-- A `module_path`: its root and the names below it. -/
def modulePath (n : Tree) : Modules.Path :=
  match pathNames (leaves n) with
  | root :: names => rootedPath root names
  | [] => ⟨.here, []⟩

/-- A `package_decl`. -/
def readPackage (w : Where) (n : Tree) : Got (Option Modules.Binding) :=
  match leaf? n .ident, (leaf? n .string).bind stringText with
  | some x, some s => (some { name := x.text, location := s, site := nodeSpan w.file n }, {})
  | _, _ => missing w n

/-- A `module_row`, at the path it registers [MOD-1]. -/
def readRowOf (w : Where) (n : Tree) : Got (Option Modules.Row) :=
  match children n "module_path" with
  | p :: deps =>
    (some { path := modulePath p, deps := deps.map fun d => (modulePath d, nodeSpan w.file d),
            site := nodeSpan w.file p }, {})
  | [] => missing w n

/-- An `entry_decl`. -/
def readEntryDecl (w : Where) (n : Tree) : Got (Option EntryDecl) :=
  match leaf? n .ident, child? n "module_path" with
  | some x, some p =>
    (some { name := x.text, path := modulePath p, noHeap := writes n "no_heap", site := nodeSpan w.file n }, {})
  | _, _ => missing w n

/-- A graph record's three lists. -/
def graphOf (f : FileId) (t : Tree) : Got GraphRecord :=
  let w : Where := { file := f }
  let bs := gather (readPackage w) (children t "package_decl")
  let rs := gather (readRowOf w) (children t "module_row")
  let es := gather (readEntryDecl w) (children t "entry_decl")
  let rest := t.kids.filter fun k => !["package_decl", "module_row", "entry_decl"].contains k.prod
  ({ bindings := bs.1, rows := rs.1, entries := es.1 },
    bs.2 ++ rs.2 ++ es.2 ++ Met.join (rest.map (unreadNode w)))

def readGraph (f : FileId) (t : Tree) : GraphRecord := (graphOf f t).1

def unreadGraph (f : FileId) (t : Tree) : List Unread := (graphOf f t).2.unread

end Kernel.ReadRecords
