module

public import Whitefoot.ReadRecords.Headers
public import Whitefoot.Modules.Written
public import Whitefoot.Rows
public import Whitefoot.Delivery

/-! # Written field selections in annotations [MOD-5, MOD-14] -/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (DeclView SelectionW SelectionBase SelectionStep Role)

def selectionStep (w : Where) (s : Tree) : SelectionStep :=
  if (child? s "range_tail").isSome || (child? s "erange").isSome then .range
  else if writes s "[" then .index
  else match leaf? s .ident with
    | some x => .field ((leaf? s .typeid).map (·.text)) x.text (tokSpan w.file x)
    | none => .deref

abbrev Roots := List (String × SelectionBase × List SelectionStep)

/-- A routed binder continues at the selected payload. Its declaration
already accounts for the payload field even if the binder is unused. -/
def paths (w : Where) (role : Role) (env : Roots) (n : Tree) : List SelectionW :=
  n.subtrees.filterMap fun p => do
    let row := p.prod == "effect_path"
    guard (row || p.prod == "place")
    let b ← child? p (if row then "epbase" else "pbase")
    let x ← leaf? b .ident
    let steps := (children b "psuffix" ++ children p (if row then "epsuffix" else "psuffix")).map (selectionStep w)
    guard (steps.any fun | .field .. => true | _ => false)
    let (base, before) := (env.lookup x.text).getD (.constant, [])
    return { role, base, name := x.text, site := tokSpan w.file x,
             steps := before ++ (if row then [.deref] else []) ++ steps }

def signatureSelections (w : Where) (formal : Bool) (sig : Modules.FnSigW) (n : Tree) : List SelectionW :=
  let env : Roots := (sig.params ++ sig.results).map fun p => (p.name, .parameter p, [])
  let rows := (child? n "effects").toList.flatMap (paths w (if formal then .fnFormal else .effectRow) env)
  let role : Role := if formal then .fnFormal else .contract
  rows ++ (child? n "contract_block").toList.flatMap fun block => block.kids.flatMap fun clause =>
    let routes := (child? clause "result_route").toList.flatMap fun q =>
      let v := (leaf? q .typeid).map (·.text)
      let name := ((leaf? q .ident).map (·.text)).orElse fun _ => sig.results.head?.map (·.name)
      (children q "fieldbind").filterMap fun b => do
        let [f, _, x] := leaves b | none
        let root ← name
        let (base, _) ← env.lookup root
        let step := SelectionStep.field v f.text (tokSpan w.file f)
        return (x.text, ({ role, base, name := root, site := tokSpan w.file f, steps := [step] } : SelectionW))
    let bound : Roots := routes.map fun (x, r) => (x, r.base, r.steps)
    routes.map (·.2) ++ paths w role (bound ++ env) clause

/-- Match the row reader's binding keys to chapter 6 statement indices. -/
def bindingRoots (w : Where) (d : DeclView) (fn : SourceFn) (positions : List SPos) : Roots :=
  let statements := Modules.indexed d.stmts
  positions.flatMap fun pos => Id.run do
    let some s := stmtAt fn.body pos | return []
    let find := fun t =>
      let site := nodeSpan w.file t
      statements.find? fun x => x.2.site == site
    let outer := find s.stmt
    let locals : Roots := match outer with
      | none => []
      | some (i, st) => (bindsAfter s).map fun x => (binderName x pos, .localAt i st.scope, [])
    let evaluated := match valueForm? s.stmt with
      | some v => find v
      | none => outer
    let some (i, st) := evaluated | return locals
    let inner : List Nat := match st.kind with
      | .atomicS _ k => [k]
      | .matchS _ arms => arms.map (·.inner)
      | _ => []
    return locals ++ inner.zipIdx.flatMap fun (k, j) =>
      (boundIn s j (pos ++ [j])).map fun (_, key) => (key, .localAt i (st.scope ++ [k]), [])

def bodySelections (w : Where) (d : DeclView) (n : Tree) : List SelectionW := Id.run do
  if !d.body then return []
  let fn := Kernel.readFn n
  let positions := bodyPositions fn.body
  let clauses := positions.flatMap fun pos => (stmtAt fn.body pos).toList.flatMap fun s =>
    if s.stmt.prod == "invariant_stmt" then [(pos, s.stmt)] else
      (s.stmt.kids.filter fun k => k.prod == "header_invariant" || k.prod == "apart_clause").map (pos, ·)
  if clauses.isEmpty then return []
  let roots : Roots := bindingRoots w d fn positions ++ d.header.params.map fun p => (p.name, .parameter p, [])
  return clauses.flatMap fun (pos, clause) =>
    let env := (scopeAt fn pos).filterMap fun (x, key) => (roots.lookup key).map (x, ·)
    clause.kids.flatMap fun k => paths w (if k.prod == "proof_use" then .certificateStep else .invariant) env k

def selectionsOf (w : Where) (n : Tree) (d : DeclView) : List SelectionW :=
  let own := if d.kind == .func then
      signatureSelections w false { params := d.header.params, results := d.header.results } n
    else []
  let formals := d.header.generics.filterMap (·.fnSig)
  let nodes := (child? n "generics").toList.flatMap fun g => (children g "gparam").flatMap (children · "fn_sig")
  let signatures := (formals.zip nodes) ++ ((d.members.map (·.sig)).zip (children n "fn_sig"))
  let invs := (children n "type_invariant").flatMap fun k =>
    let binder := ((leaves k).filter (satisfies · .ident)).getLast?
    paths w .invariant (binder.toList.map fun x => (x.text, .invariantSelf, [])) k
  (signatures.flatMap fun (sig, s) => signatureSelections w true sig s) ++ own ++ invs ++ bodySelections w d n

end Kernel.ReadRecords
