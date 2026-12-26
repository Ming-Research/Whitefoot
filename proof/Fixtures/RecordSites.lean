import Whitefoot.Modules.Written

/-!
# A record view with its sites changed

Section C of `lake exe runs` compares a transcribed record with what the
reader of records gives for the case's bytes. `mapSites` changes every site a
view holds, which takes them away to compare the rest.
-/

namespace Kernel.Modules.Records

open Kernel.Modules

variable (s : Site → Site)

mutual
def step : PStep → PStep
  | .field n => .field n
  | .payload v f => .payload v f
  | .index a => .index (atom a)
  | .range a b => .range (atom a) (atom b)
  | .referent => .referent

def stepList : List PStep → List PStep
  | [] => []
  | x :: xs => step x :: stepList xs

def place : PlaceW → PlaceW
  | ⟨b, steps, site⟩ => ⟨b, stepList steps, s site⟩

def atom : AtomW → AtomW
  | .lit t sfx site => .lit t sfx (s site)
  | .read p => .read (place p)
  | .move p => .move (place p)
  | .borrow p => .borrow (place p)
end

def call (c : CallW) : CallW :=
  { c with args := c.args.map fun (n, a) => (n, atom s a), calleeSite := c.calleeSite.map s, site := s c.site }

def expr : ExprW → ExprW
  | .atom a => .atom (atom s a)
  | .infix op l r site => .infix op (atom s l) (atom s r) (s site)
  | .call c => .call (call s c)

def stmt (x : StmtW) : StmtW :=
  { x with
    site := s x.site
    kind := match x.kind with
      | .letE n e => .letE n (expr s e)
      | .letProp n e => .letProp n (expr s e)
      | .letList ns c => .letList ns (call s c)
      | .letDestr q bare bs rest src moved => .letDestr q bare bs rest (place s src) moved
      | .assign t e live => .assign (place s t) (expr s e) live
      | .call c => .call (call s c)
      | .ret es => .ret (es.map (expr s))
      | .give e => .give (expr s e)
      | .forLoop l b lo hi inner => .forLoop l b (atom s lo) (atom s hi) inner
      | .ifS e a b => .ifS (expr s e) a b
      | .matchS e arms => .matchS (expr s e) (arms.map fun a => { a with site := s a.site })
      | k => k }

def use (u : Use) : Use := { u with site := s u.site }

def arguments (a : ArgumentSites) : ArgumentSites :=
  { argument := s a.argument, left := a.left.map s, right := a.right.map s, operator := a.operator.map s,
    instanceSite := a.instanceSite.map s }

/-- A declaration with its sites changed, and the tables that hold nothing
but sites. -/
def decl (d : DeclView) : DeclView :=
  { d with
    site := s d.site
    header := { d.header with generics := d.header.generics.map fun g =>
      { g with groupSite := g.groupSite.map s, site := g.site.map s } }
    fields := d.fields.map fun f => { f with site := s f.site }
    members := d.members.map fun m => { m with site := s m.site }
    entries := d.entries.map fun e => { e with site := s e.site, qualifierSite := e.qualifierSite.map s }
    clientNames := d.clientNames.map fun (u, f) => (use s u, f)
    rawArgSites := d.rawArgSites.map fun (i, x) => (i, s x)
    rawQualifierSites := d.rawQualifierSites.map fun (i, x) => (i, s x)
    argumentSites := d.argumentSites.map fun (k, a) => (k, arguments s a)
    stmts := d.stmts.map (stmt s) }

def item : ItemView → ItemView
  | .heap site => .heap (s site)
  | .aliasItem a => .aliasItem { a with pathSite := a.pathSite.map s, site := s a.site }
  | .decl d => .decl (decl s d)

/-- A record with `s` applied to every site it must hold: the parts that hold
sites alone, or only the names of an interface's clients, are empty. -/
def required (r : RecordView) : RecordView :=
  { r with
    items := r.items.map fun i => match item s i with
      | .aliasItem a => .aliasItem { a with pathSite := none }
      | .decl d =>
        .decl { d with
          argumentSites := [], rawArgSites := [], rawQualifierSites := [], clientNames := []
          entries := d.entries.map fun e => { e with qualifierSite := none }
          header := { d.header with generics := d.header.generics.map fun g => { g with groupSite := none, site := none } }
          stmts := d.stmts.map fun x => { x with kind := match x.kind with
            | .letE n (.call c) => .letE n (.call { c with calleeSite := none })
            | .letProp n (.call c) => .letProp n (.call { c with calleeSite := none })
            | .letList ns c => .letList ns { c with calleeSite := none }
            | .assign t (.call c) live => .assign t (.call { c with calleeSite := none }) live
            | .call c => .call { c with calleeSite := none }
            | .ret es => .ret (es.map fun
                | .call c => .call { c with calleeSite := none }
                | e => e)
            | .give (.call c) => .give (.call { c with calleeSite := none })
            | .ifS (.call c) a b => .ifS (.call { c with calleeSite := none }) a b
            | .matchS (.call c) arms => .matchS (.call { c with calleeSite := none }) arms
            | k => k } }
      | i => i
    uses := [] }

/-- A record without its sites. -/
def siteless (r : RecordView) : RecordView := required (fun _ => default) r

end Kernel.Modules.Records
