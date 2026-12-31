module

public import Whitefoot.ReadRecords.Exprs

/-!
# Relations and contract clauses (REL-1)

A clause is read into the tokens MOD-15 compares [MOD-15], one for each token
of the source except that a path is one token and a generic literal is two, its
text through the `_` and the type its suffix names [FORM-5]: a name is a binder
where its own scope declares it in the domain its position selects [TYPE-6],
and a path otherwise. Everything else a clause writes is itself.
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (STok)

/-- The names a clause may use as binders, by the domain of the position. -/
structure Binders where
  types : List String := []
  callables : List String := []
  values : List String := []

def nameOrPath (binders : List String) (t : Tok) : STok :=
  if binders.contains t.text then .binder t.text else .path (pathOf [t])

/-- What a name of a domain gives beside its token: nothing for a binder. -/
def nameMet (w : Where) (dom : Modules.Domain) (binders : List String) (t : Tok) : Met :=
  if binders.contains t.text then {} else nameUse w dom t

/-- The name a generic literal's suffix writes: the end of the literal's own
token. -/
def suffixName (t : Tok) (s : String) : Tok := { t with text := s, start := t.stop - s.utf8ByteSize }

/-- A token that is no name of its own: itself, or a generic literal, whose
suffix names a type [FORM-5]. -/
def leafTokens (w : Where) (b : Binders) (t : Tok) : Got (List STok) :=
  match literalParts t with
  | (body, [.name ⟨.here, [s]⟩ 0]) =>
    ([.lit (body ++ "_"), nameOrPath b.types (suffixName t s)], nameMet w .typeName b.types (suffixName t s))
  | _ => ([.lit t.text], {})

/-- The head of a callee: its path, or a function parameter's name. -/
def calleeHead (b : Binders) (c : CalleeParts) : STok :=
  match c.path with
  | [t] => if c.pack.isSome then .path (pathOf [t]) else nameOrPath b.callables t
  | ts => .path (pathOf ts)

/-- A callee's tokens in a clause, `args` being those of its group's
arguments. -/
def calleeTokens (b : Binders) (c : CalleeParts) (args : List STok) : List STok :=
  calleeHead b c :: args ++ (c.member.toList.flatMap fun m => [.lit "::", .lit m.text])

/-- A callee whose group's arguments `read` reads. `argument` says that it is a
function argument's, which names a function wherever it writes no member
[FN-3]. -/
def calleeAt (read : Tree → Got (List STok)) (w : Where) (b : Binders) (argument : Bool) (n : Tree) : Got (List STok) :=
  let parts := partsOf n
  let rs := (parts.pack.map fun k => children k "targs").toList.flatten.map read
  let own := parts.pack.isNone && parts.names.length == 1 && parts.names.all fun t => b.callables.contains t.text
  (calleeTokens b parts (rs.flatMap (·.1)), (if own then {} else parts.lookup w argument) ++ Met.join (rs.map (·.2)))

/-- A `function_arg`: `fn`, its callee and its explicit arguments. -/
def argumentAt (read : Tree → Got (List STok)) (w : Where) (b : Binders) (n : Tree) : Got (List STok) :=
  match n.kids with
  | _ :: c :: rest =>
    let c := calleeAt read w b true c
    let rs := rest.map read
    (.lit "fn" :: c.1 ++ rs.flatMap (·.1), c.2 ++ Met.join (rs.map (·.2)))
  | _ => ([], unreadNode w n)

/-- The tokens of a node of a relation, with the uses its paths make. Every
production is read here: one with no arm of its own writes its tokens and its
children's in order. -/
def clauseAt : Nat → Where → Binders → Tree → Got (List STok)
  | _, w, b, .leaf t => leafTokens w b t
  | 0, w, _, n => ([], unreadNode w n)
  | fuel + 1, w, b, .node p kids =>
    let n := Tree.node p kids
    let below (ns : List Tree) : Got (List STok) :=
      let rs := ns.map (clauseAt fuel w b)
      (rs.flatMap (·.1), Met.join (rs.map (·.2)))
    -- the leaves that satisfy `t` give what `f` says, and the others themselves
    let withNames (t : Terminal) (f : Tok → STok) (met : Tok → Met := fun _ => {}) : Got (List STok) :=
      let rs := kids.map fun
        | .leaf x => if satisfies x t then ([f x], met x) else leafTokens w b x
        | k => clauseAt fuel w b k
      (rs.flatMap (·.1), Met.join (rs.map (·.2)))
    if p == "pbase" || p == "const" then
      withNames .ident (nameOrPath b.values) (nameMet w .value b.values)
    else if p == "result_route" || p == "range_clause" || p == "range_binder" then
      withNames .ident fun x => .binder x.text
    else if p == "fieldbind" then
      match leaves n with
      | [f, c, x] => ([.lit f.text, .lit c.text, .binder x.text], {})
      | _ => ([], unreadNode w n)
    else if p == "callee" then
      calleeAt (clauseAt fuel w b) w b false n
    else if p == "function_arg" then
      argumentAt (clauseAt fuel w b) w b n
    else if p == "type_path" then
      let names := pathNames (leaves n)
      ([.path (pathOf names)], pathUse w .typeName (pathOf names) (nodeSpan w.file n))
    else if p == "type" then
      withNames .typeid (nameOrPath b.types) (nameMet w .typeName b.types)
    else below kids

def readRelation (w : Where) (b : Binders) (n : Tree) : Got (List STok) := clauseAt (steps n) w b n

mutual
/-- The names a clause declares for itself: a range clause's variables and a
route's binders [REL-3]. -/
def clauseBinders : Tree → List String
  | .leaf _ => []
  | .node p kids =>
    (if p == "range_binder" then ((leaf? (.node p kids) .ident).map (·.text)).toList
     else if p == "fieldbind" then (((leaves (.node p kids)).filter (satisfies · .ident)).drop 1).map (·.text)
     else []) ++ clauseBindersIn kids

def clauseBindersIn : List Tree → List String
  | [] => []
  | k :: ks => clauseBinders k ++ clauseBindersIn ks
end

/-- What stands between a clause's keyword and its `;`. -/
def clauseBody (w : Where) (b : Binders) (n : Tree) : Got (List STok) :=
  let b := { b with values := b.values ++ clauseBinders n }
  let rs := (n.kids.drop 1).dropLast.map (readRelation w b)
  (rs.flatMap (·.1), Met.join (rs.map (·.2)))

/-- One clause of a contract block. -/
def readClause (w : Where) (b : Binders) (n : Tree) : Got (Option Modules.Clause) :=
  if n.prod == "requires_clause" then
    let r := clauseBody w b n; (some (.requires r.1), r.2)
  else if n.prod == "ensures_clause" then
    let r := clauseBody w b n; (some (.ensures r.1), r.2)
  else if n.prod == "contract_define" then
    match leaf? n .ident, child? n "relation" with
    | some x, some e => let r := readRelation w b e; (some (.define x.text r.1), r.2)
    | _, _ => missing w n
  else missing w n

/-- A `contract_block`'s clauses in written order. A definition's name is
visible in every clause here; TYPE-6 judges a use before it. -/
def readContract (w : Where) (b : Binders) : Option Tree → Got (List Modules.Clause)
  | none => ([], {})
  | some n =>
    let cs := n.kids.filter (·.prod != "")
    let defs := (cs.filter (·.prod == "contract_define")).filterMap fun c => (leaf? c .ident).map (·.text)
    gather (readClause { w with role := .contract } { b with values := b.values ++ defs }) cs

/-- The uses of the paths a relation or a certificate writes, for the forms
whose content a later reader takes from the parse tree. -/
def readUses (w : Where) (n : Tree) : Met := (readRelation w {} n).2

end Kernel.ReadRecords
