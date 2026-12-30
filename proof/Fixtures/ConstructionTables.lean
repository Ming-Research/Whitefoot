import Fixtures.ProgramSource
import Whitefoot.ConstructionReading
import Fixtures.ReadBodyTypes
import Fixtures.ChapterSetting
import Fixtures.TypeStops
import Whitefoot.ReadingTables

/-! # Construction lookups for an enum and a struct in one body -/

namespace Probe.ConstructionTables
open Kernel Kernel.Modules.Fixtures.Forms Kernel.ReadBodies.Fixtures

private def program :=
  "struct Flag { value: Bool; } " ++
  "fn flags() -> result: Flag pure { let b = True(); return Flag(value: b); }"

private def flag : Ty := .named (.program bundleModule "Flag") [] [] []
private def decl : Decl := { fields := [{ name := "value", ty := Ty.bool }] }
private def input : ChapterInput := { ChapterSettingCases.input with inv := Inventory.of [("Flag",decl)] }

private def exprs (i : Nat) : List Tree :=
  ((stmtAt (bodyOf program "flags") [i]).elim [] Tree.own).filter (·.prod == "expr")

private def answers (i : Nat) :=
  (typesOf program ⟨.decl bundleModule "flags",[],[]⟩ "flags").map fun bt =>
    (exprs i).map (bt.expr [i])

#guard accepted program
#guard answers 0 == some [own Ty.bool]
#guard answers 1 == some [own flag]
#guard (cellsOf (programOf program)).cells.fields flag == [Ty.bool]

private def params := { TypeStops.prm with callee := ReadProgram.calleeAt [] }

private def lookup (call : Tree) : Option Ty := do
  let c ← call.kids.find? (·.prod == "callee")
  match calleePath (c.tokens.length * 4 + 8) c with
  | ["True"] => some Ty.bool
  | ["Flag"] => some flag
  | _ => none

private def types := { TypeStops.types with construction := lookup }

private def source := readSource (.node "program" (itemsOf (headText ++ program ++ mainText)))

private def tagAt (i : Nat) (t : Ty) : Option Nat := do
  let call ← (← (exprs i).head?).kids.head?
  guard (lookup call == some t)
  let .construction tag _ := resolveCall params source call | none
  return tag

#guard tagAt 0 Ty.bool == some 1
#guard tagAt 1 flag == some 0
#guard fitsTy input.cells flag (.agg false 0 (.full (.agg false 1 .nil) .nil))
#guard !fitsTy input.cells flag (.agg false 1 (.full (.agg false 1 .nil) .nil))

theorem tables : RowTypeTables types input.cells params source := by
  apply RowTypeTables.ofReader input types params source [] rfl
  intro ck t found
  simp only [types,lookup,Tree.kids] at found
  cases node : ck.find? (·.prod == "callee") with
  | none => rw [node] at found; cases found
  | some c =>
    rw [node] at found
    simp only [bind,Option.bind] at found
    split at found
    · cases found; exact .inl rfl
    · rename_i path
      cases found
      exact .inr ⟨_,_,_,_,decl,c,"Flag",rfl,rfl,rfl,rfl,rfl,node,path,rfl⟩
    · cases found

end Probe.ConstructionTables

namespace Probe.GenericConstructions
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance : DecidableEq Ty := Ty.decEq

-- Check the body type, rewritten path, tag and whole value against one another.
def checkPair (bits : Nat) : Bool := Id.run do
  let b := builtOf given paired
  let id := DeclId.program (bundleModuleOf paired) "Two"
  let name := ReadRecords.instanceName ⟨.decl (bundleModuleOf paired) "both", [[.head s!"u{bits}" 0]], []⟩
  let some f := b.source.fn? name | return false
  let some bt := b.types name | return false
  let some s := stmtAt f.body [0] | return false
  let some e := s.own.find? (·.prod == "expr") | return false
  let some c := e.kids.head? | return false
  let some q := c.kids.find? (·.prod == "callee") | return false
  let path := calleePath (q.tokens.length * 4 + 8) q
  let .construction tag fs := calleeAt [] b.source path | return false
  let u := Ty.int bits false
  let t := Ty.named id [u,u] [] []
  let tc := b.relationInput.cells
  let v := Owned.int bits false 1
  let ps := Parts.ofList [some v, some v]
  return path == [nominalName id] && tag == 0 && fs == ["a","b"] &&
    bt.expr [0] e == some (t, .own) && fieldTypes tc t tag == some [u,u] &&
    fitsTy tc t (.agg false tag ps) && !fitsTy tc t (.agg true tag ps) &&
    !fitsTy tc t (.agg false 1 ps)

#guard checkPair 8
#guard checkPair 64

-- No equality links the original call to the rewritten one. Even the empty
-- child list passes for a prelude constructor given an answer for it.
example {b : Built} {cx : TCtx} {pt c n v st u} (h : cx.inv = b.inv)
    (a : ((constructionTy cx pt c (.prelude n) v).run st).1 = some (.owned u)) :
    RowTypeTables.ReadCall b [] (u.subst [] [] []) :=
  ⟨cx,pt,c,_,v,st,u,[],[],[],h,a,rfl,by intros; contradiction⟩

-- The program-struct side can be met without any law on the resulting value.
example {b : Built} {cx : TCtx} {pt c m n st u ck q} (h : cx.inv = b.inv)
    (a : ((constructionTy cx pt c (.program m n) none).run st).1 = some (.owned u))
    (node : List.find? (fun (t : Tree) => t.prod == "callee") ck = some q)
    (path : calleePath (q.tokens.length * 4 + 8) q = [nominalName (.program m n)])
    (σ ρ φ) : RowTypeTables.ReadCall b ck (u.subst σ ρ φ) :=
  ⟨cx,pt,c,_,none,st,u,σ,ρ,φ,h,a,rfl,fun _ _ _ _ _ _ => ⟨_,node,path⟩⟩

-- Use the original call of both, and the actual substitutions of its instances.
def pairLookup (b : Built) (ck : List Tree) :
    Option {t : Ty // RowTypeTables.ReadCall b ck t} := do
  let q ← ck.find? (·.prod == "callee")
  let tok ← q.tokens.head?
  let (ix, _, _) := b.spread.back tok.start tok.stop
  let (piece, _) ← b.units[ix]?
  let i ← piece.inst
  let (m, f, d) ← Modules.definitionOf b.parts.raw i.fn
  let decl ← declarationNode b.parts.trees f d
  let s ← stmtAt (readFn decl).body [0]
  let (j, _) ← ReadBodies.recordOf f d (ReadBodies.evaluatedNode s)
  let e ← s.own.find? (·.prod == "expr")
  let call ← e.kids.head?
  let c ← (ReadRecords.readCall {file := f} call).1
  let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m f d
  let cx := (typeDecl sc b.inv).2
  let (σ, ρ) ← instanceArgs b.inv 1 i.tys
  let φ ← instanceFns b.inv i.fns
  let (some (.construct id v), st) := (resolveCallee cx (some j) c).run {} | none
  let cx' := {cx with inv := b.inv}
  match h : ck.find? (·.prod == "callee") with
  | some q =>
    if path : calleePath (q.tokens.length * 4 + 8) q = [nominalName id] then
      match ht : ((constructionTy cx' (some j) c id v).run st).1 with
      | some (.owned u) => return ⟨u.subst σ ρ φ, cx',some j,c,id,v,st,u,σ,ρ,φ,rfl,ht,rfl,
          fun _ _ _ _ _ _ => ⟨q,h,path⟩⟩
      | _ => none
    else none
  | none => none

def pairTypes (b : Built) : SourceTypes Ty :=
  {Probe.TypeStops.types with construction := fun c => (pairLookup b c.kids).map Subtype.val}

theorem wholeLaw (o : Outer) (sel : Selected) :
    let b := builtOf given paired
    RowTypeTables (pairTypes b) b.relationInput.cells (rowInputs b o sel) b.source := by
  apply RowTypeTables.actualReading
  intro ck t eq
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact a.property

def usesBoth (bits : Nat) : Bool := Id.run do
  let b := builtOf given paired
  let name := ReadRecords.instanceName ⟨.decl (bundleModuleOf paired) "both", [[.head s!"u{bits}" 0]], []⟩
  let some f := b.source.fn? name | return false
  let some s := stmtAt f.body [0] | return false
  let some e := s.own.find? (·.prod == "expr") | return false
  let some c := e.kids.head? | return false
  let u := Ty.int bits false
  return (pairTypes b).construction c == some (.named (.program (bundleModuleOf paired) "Two") [u,u] [] [])

#guard usesBoth 8
#guard usesBoth 64

-- A callee alone (no arguments or parentheses) is not the original
-- construction. Our lookup still supplies a proof of ReadCall for it.
def notTheCall : Bool := Id.run do
  let b := builtOf given paired
  let name := ReadRecords.instanceName ⟨.decl (bundleModuleOf paired) "both", [[.head "u8" 0]], []⟩
  let some f := b.source.fn? name | return false
  let some s := stmtAt f.body [0] | return false
  let some e := s.own.find? (·.prod == "expr") | return false
  let some c := e.kids.head? | return false
  let some q := c.kids.find? (·.prod == "callee") | return false
  return c.kids.length > 1 && (pairLookup b [q]).isSome
#guard notTheCall

def pathOf (ck : List Tree) :=
  (ck.find? (·.prod == "callee")).map (fun q => calleePath (q.tokens.length * 4 + 8) q)

theorem transfer {b : Built} {first second : List Tree} {t : Ty}
    (h : RowTypeTables.ReadCall b first t) (same : pathOf first = pathOf second) :
    RowTypeTables.ReadCall b second t := by
  obtain ⟨cx,pt,c,id,v,st,u,σ,ρ,φ,inv,typed,sub,name⟩ := h
  refine ⟨cx,pt,c,id,v,st,u,σ,ρ,φ,inv,typed,sub,?_⟩
  intro m n d i f k
  obtain ⟨q,hq,path⟩ := name m n d i f k
  unfold pathOf at same
  rw [hq,Option.map_some,path] at same
  exact Option.map_eq_some_iff.mp same.symm

def callKids (b : Built) (bits : Nat) : Option (List Tree) := do
  let name := ReadRecords.instanceName ⟨.decl (bundleModuleOf paired) "both", [[.head s!"u{bits}" 0]], []⟩
  let f ← b.source.fn? name
  let s ← stmtAt f.body [0]
  let e ← s.own.find? (·.prod == "expr")
  let c ← e.kids.head?
  return c.kids

-- Each actual lookup has its own proof. Apply transfer to the other
-- real call, keeping the original proof's result type.
def swapped (b : Built) : Option Bool := do
  let first ← callKids b 8
  let second ← callKids b 64
  let t ← pairLookup b first
  let u ← pairLookup b second
  if e : pathOf first = pathOf second then
    let wrong : {v : Ty // RowTypeTables.ReadCall b second v} := ⟨t.val,transfer t.property e⟩
    return wrong.val != u.val
  else none

#guard swapped (builtOf given paired) == some true
end Probe.GenericConstructions
