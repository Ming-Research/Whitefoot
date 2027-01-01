module

public import Whitefoot.ReadRecords.Clauses

/-!
# Generic lists, signatures and contracts (GRAM-2, EFF-1)
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (Param Generic FnSigW STok TyW Use Site)

/-! ## Parameters and results -/

/-- A `param` or a `result_binding`: `&` before the type makes a reference
kind, and `[` after it a contiguous run's. -/
def readParam (cls : RootClass) (w : Where) (n : Tree) : Got (Option Param) :=
  let t := if (child? n "rtype").isSome then typeOf w n "rtype" else typeOf w n
  match leaf? n .ident with
  | some x =>
    let run : List Spelled := if writes n "[" then
        [{ tok := .run, sites := { argument := spanOf w.file (n.tokens.drop 3) } }] else []
    let ty := run ++ t.1
    (some { name := x.text, kind := if writes n "&" then "&" else "", ty := spelledToks ty },
      t.2 ++ { roots := [{ cls, items := ty }] })
  | none => missing w n

/-! ## Effect rows [EFF-1] -/

/-- An effect: its direction, its formal root and each of its suffixes. -/
def readEffect (w : Where) (n : Tree) : List STok × Met :=
  match (leaves n).head?, child? n "effect_path" with
  | some dir, some p =>
    match child? p "epbase" with
    | some b => (.lit dir.text :: .binder (String.join (b.tokens.map (·.text))) ::
        (children p "epsuffix").map (fun s => .lit (String.join (s.tokens.map (·.text)))), {})
    | none => ([.lit dir.text], unreadNode w n)
  | some dir, none => ([.lit dir.text], unreadNode w n)
  | none, _ => ([], unreadNode w n)

/-- An `effects` row. -/
def readRow (w : Where) (n : Tree) : Got (List STok) :=
  let rs := (children n "effect").map (readEffect w)
  ((if writes n "pure" then [.lit "pure"] else []) ++ rs.flatMap (·.1), Met.join (rs.map (·.2)))

/-! ## What a `fn_decl` and a `fn_sig` share -/

/-- The parameters, results, row, `waits`, `repeatable` and contract of a `fn_decl` or a
`fn_sig`, `outer` being the names of the declaration around it that its
clauses may use. -/
def readSignature (cls : RootClass) (w : Where) (outer : Binders) (n : Tree) : Got FnSigW :=
  let ps := gather (readParam cls w) (((child? n "param_list").map (children · "param")).getD [])
  let rs := gather (readParam cls w) (children n "result_binding")
  let row := match child? n "effects" with
    | some e => readRow w e
    | none => ([], unreadNode w n)
  let names := (ps.1 ++ rs.1).map (·.name)
  let cs := readContract w { outer with values := outer.values ++ names } (child? n "contract_block")
  ({ params := ps.1, results := rs.1, row := row.1, waits := writes n "waits",
     repeatable := writes n "repeatable", clauses := cs.1 },
    ps.2 ++ rs.2 ++ row.2 ++ cs.2)

/-! ## Generic lists -/

/-- What a written group argument is when the view keeps it as a binder: a
name written alone, a decimal literal or a primitive type's keyword
[FN-3]. -/
def singleArgument : TyW → Option String
  | [.prim kw] => some kw
  | [.name q 0] => q.single?
  | [.const { left := .num n, op := none }] => some (toString n)
  | [.const { left := .name s, op := none }] => some s
  | _ => none

/-- A group introduction's interface: the names of its path and its
arguments, which stand in a `pack_use` or after a `type_path`. -/
def groupParts (n : Tree) : List Tok × Option Tree :=
  match child? n "pack_use" with
  | some k => (packName k, child? k "targs")
  | none => (((child? n "type_path").map fun p => pathNames (leaves p)).getD [], child? n "targs")

/-- A `gparam`. -/
def readGeneric (w : Where) (outer : Binders) (n : Tree) : Got (Option Generic) :=
  let site := some (nodeSpan w.file n)
  match child? n "fn_sig" with
  | some s =>
    match leaf? s .ident with
    | some x =>
      let sig := readSignature .formal { w with role := .fnFormal } outer s
      (some { name := x.text, kind := "fn", fnSig := some sig.1, site }, sig.2)
    | none => missing w n
  | none =>
    if writes n "interface" then
      let (names, list) := groupParts n
      let args := readTargs w list
      let q := pathOf names
      let toks := args.1.map spelledToks
      (some { name := (names.getLast?.map (·.text)).getD "", kind := "interface", group := some q,
              groupSite := if q.single?.isSome then some (spanOf w.file names) else none,
              binders := toks.filterMap singleArgument,
              others := (Modules.indexed toks).filter fun (_, t) => (singleArgument t).isNone, site },
        pathUse w .typeName q (spanOf w.file names) ++ args.2)
    else if writes n "const" then
      let t := typeOf w n
      match leaf? n .ident with
      | some x => (some { name := x.text, kind := "const", ty := spelledToks t.1, site },
          t.2 ++ { roots := [{ cls := .constParam, items := t.1 }] })
      | none => missing w n
    else
      match (leaves n).filter (satisfies · .typeid) with
      | x :: rest =>
        let bound := match child? n "capability_bound" with
          | some b => (leaves b).head?
          | none => rest.head?
        (some { name := x.text, bound := bound.map (·.text), site }, {})
      | [] => missing w n

/-- The binders a generic list gives a clause, by domain. -/
def headerBinders (gs : List Generic) : Binders :=
  gs.foldl (init := {}) fun b g =>
    if g.kind == "fn" then { b with callables := b.callables ++ [g.name] }
    else if g.kind == "const" then { b with values := b.values ++ [g.name] }
    else if g.kind == "interface" then
      { b with types := b.types ++ g.binders.filter Modules.isTypeId,
               values := b.values ++ g.binders.filter (!Modules.isTypeId ·) }
    else { b with types := b.types ++ [g.name] }

/-- The names the parameters of a generic list declare for the signatures
beside them, from their tree. -/
def listBinders (gs : List Tree) : Binders :=
  headerBinders (gs.map fun g =>
    match child? g "fn_sig" with
    | some s => { name := ((leaf? s .ident).map (·.text)).getD "", kind := "fn" }
    | none =>
      if writes g "interface" then
        { name := "", kind := "interface",
          binders := (readTargs { file := default } (groupParts g).2).1.filterMap (singleArgument ∘ spelledToks) }
      else if writes g "const" then { name := ((leaf? g .ident).map (·.text)).getD "", kind := "const" }
      else { name := ((leaf? g .typeid).map (·.text)).getD "" })

/-- An optional `generics` list, with its binders for the clauses of its
declaration. -/
def readGenerics (w : Where) (list : Option Tree) : Got (List Generic) :=
  let gs := (list.map (children · "gparam")).getD []
  gather (readGeneric w (listBinders gs)) gs

/-! ## The names MOD-14 reads -/

/-- The names a declaration's header writes that are not its own generic
parameters, each with the field whose type it is in. A bound is no name of a
declaration [FN-3] and stands in none. -/
def clientNames (own : Binders) (field : Option (Option String × String)) (names : List Use) : List (Use × Option (Option String × String)) :=
  names.filterMap fun u =>
    match u.kind with
    | .path dom q =>
      let binders := match dom with
        | .typeName => own.types
        | .callable => own.callables
        | .value => own.values
      if q.single?.any binders.contains then none else some (u, field)
    | _ => none

end Kernel.ReadRecords
