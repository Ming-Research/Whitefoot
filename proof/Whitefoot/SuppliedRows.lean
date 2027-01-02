module

public import Whitefoot.ViewsAgree
public import Whitefoot.SuppliedSites
public import Whitefoot.StateCallLengths
public import Whitefoot.StateProof.SuppliedComparison

/-! # Declaration and event checks for calls of supplied definitions -/

@[expose] public section


namespace Kernel

variable {T K : Type} [DecidableEq T]

/-- The resolver for a supplied declaration reads parameter-relative paths.
It has no node index. The ordinary node checks still apply to source code. -/
def suppliedRowsAgree (bodies : OwnProgram T) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) (decl : String → OverlapAt T) : Bool :=
  functionsAgree bodies prog vm && signaturesAgree bodies prog vm &&
  bodiesAgree bodies prog states vm && rowsAgree bodies prog states vm &&
  functionsAll bodies prog vm fun _ b f =>
    f.body.isSome || f.host || (f.boundary.supplied && (decl f.name).sameRow f.boundary.row b.row)

/-- A call event must actually have the row that argumentsAt compares.
A start has a value vector instead. Require its declaration too. -/
def eventRowPresent (bodies : OwnProgram T) (e : Ev T) : Bool :=
  match e with
  | .start k .. => bodies[k]?.isSome
  | .call .. | .update .. => (e.calledRow bodies).isSome
  | _ => false

/-- Keep the static callee number and the caller node tied to this event.
The selected implementation can have another number. -/
def suppliedEvent [TypeSys T] (tc : TypeCells T) (bodies : OwnProgram T) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) (fn : Nat)
    (pr : Nat → Query T → Bool) (j : Nat) (st : AState T) : Bool :=
  match bodies[fn]? with
  | none => false
  | some body =>
    match (body.nodes[j]?).bind (·.evs.getLast?) with
    | none => false
    | some e =>
      let c : Ctx T := { tc, pr, body, node := j, counted := countedAt body j }
      eventRowPresent bodies e &&
        ((viewAt prog states vm fn j).any fun (_, v, n, _) =>
          sameNode vm fn (v.node n) e &&
            sameWriteDeclaration bodies vm ((body.nodes[j]?).bind (·.formalRow)) (v.node n) e) &&
        argumentsAt tc bodies prog states vm fn c st e && writesFromRows bodies

def valueRow [TypeSys T] (b : Boundary T K) : Bool :=
  b.params.all (·.mode == .owned) && (eff1Check b.params b.row).isNone

/-- The selected target and the formal site have distinct lookups. Compare
the state's full row and contract paths with the selected declaration
before checking refinement. A start has two value-only signatures. -/
def selectionCore [TypeSys T] [ContractReads K] {σ : StateSetting}
    (prog : Prog T K) (site : CallSite) (formalName : Option String) (selected : Option CallTarget)
    (declaration : String → Option (EntrySig σ)) (entry : SourcePt) : Bool := Id.run do
  let some t := selected | return false
  let .supplied pt := t.kind | return false
  let some f := prog.fn? t.name | return false
  let some sig := declaration t.name | return false
  let some formal := boundaryOf prog site.callee | return false
  let actual := f.boundary
  return site.targetName == t.name && pt == entry && f.body.isNone && !f.host && actual.supplied && sig.fn == t.name &&
    t.params == actual.params.map (fun p => (p.name, p.mode)) &&
    sig.params.map (fun p => (p.1, p.2.2)) == actual.params.map (fun p => (p.name, p.mode != .owned)) &&
    actual.regionsRead σ t.name &&
    (actual.refParams.all fun x => (sig.contractPaths x).all fun q => (actual.contractPaths x).contains q) &&
    site.callee == formalName.getD t.name &&
    (site.callee == t.name || StateProof.SuppliedComparison.agrees actual formal site.args)

def suppliedSelection [TypeSys T] [ContractReads K] {σ : StateSetting}
    (prog : Prog T K) (site : CallSite) (formalName : Option String) (selected : Option CallTarget)
    (declaration : String → Option (EntrySig σ)) (entry : SourcePt) : Bool :=
  selectionCore prog site formalName selected declaration entry &&
    (!site.starts || selected.any fun t =>
      (boundaryOf prog t.name).any valueRow && (boundaryOf prog site.callee).any valueRow)

omit [DecidableEq T] in
/-- WAIT-3 and EFF-1 together leave a start with no row entries.
The reads and moves of the launching expression still belong to the caller. -/
theorem start_row_empty [TypeSys T] {b : Boundary T K}
    (values : ∀ p ∈ b.params, p.mode = .owned) (formed : eff1Check b.params b.row = none) :
    b.row = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨p, hp, _⟩ := List.mem_map.mp (eff1Check_entry formed he).1
  obtain ⟨mem, diff⟩ := List.mem_filter.mp hp
  simp [values p mem] at diff

/-- The values are those evaluated at the caller. Compare the entire vector,
including saved names, with the control and then with the new activation. -/
def installedArgs (target : CallTarget) (operands : List Held) (args : List (String × Held))
    (after : Store) (act : ActId) : Bool :=
  match passArgs target.params operands with
  | .error _ => false
  | .ok ordinary => decide (args = boundArgs target.referenceParams ordinary) &&
      args.all fun (x, h) => after.root? (.binding act x) == some h

/-- The node selects the site. The caller and token select the instance.
The same control supplies the entry, argument list and kind of transfer. -/
def suppliedAt [TypeSys T] [ContractReads K] {σ : StateSetting}
    (tc : TypeCells T) (bs : OwnProgram T) (fs : Prog T K) (states : String → Nat → OverlapAt T)
    (vm : ViewMap) (resolver : String → OverlapAt T) (k j : Nat) (pr : Nat → Query T → Bool)
    (st : AState T) (site : CallSite) (prm : RowParams) (pt : SourcePt) (offset : Nat)
    (declaration : String → Option (EntrySig σ)) (entry : SourcePt)
    (starts : Bool) (operands : List Held) (args : List (String × Held)) (after : Store) (act : ActId) : Bool :=
  let selected := prm.target pt.fn offset
  suppliedRowsAgree bs fs states vm resolver &&
    suppliedEvent tc bs fs states vm k pr j st &&
    decide (((viewAt fs states vm k j).bind fun (_, b, i, _) => (b.node i).callSite?) = some site) &&
    decide (site.starts = starts) &&
    suppliedSelection fs site ((prm.formal pt.fn offset).map (·.name)) selected declaration entry &&
    (selected.any fun t => installedArgs t operands args after act) &&
    (!starts || (decide (args.map Prod.snd = operands) && operands.all fun h => h.targets.isNone))

def substitutesRow : Ev T → Bool
  | .call .. | .update .. => true
  | _ => false

/-- The declaration determines the recorded writes in both directions.
They include the writes of the implementation.
The presence check rules out the vacuous none case for calls and updates. -/
theorem event_writes [TypeSys T] {tc : TypeCells T} {bs : OwnProgram T} {fs : Prog T K}
    {states : String → Nat → OverlapAt T} {vm : ViewMap} {k j : Nat}
    {pr : Nat → Query T → Bool} {st : AState T} {b : Body T} {n : Node T} {e : Ev T}
    (ok : suppliedEvent tc bs fs states vm k pr j st = true)
    (body : bs[k]? = some b) (node : b.nodes[j]? = some n) (last : n.evs.getLast? = some e)
    (ordinary : substitutesRow e = true) :
    ∃ sub ws row, e.calledRow bs = some (sub, ws) ∧
      e.declaredEffects bs n.formalRow = some row ∧
      (ws.all ((substitutedWrites row).contains ·) = true ∧
        (substitutedWrites row).all (ws.contains ·) = true) ∧
      writesCoveredBy sub row = true := by
  simp only [suppliedEvent, body, node, Option.bind_some, last, Bool.and_eq_true] at ok
  have present := ok.1.1.1
  have someRow : (e.calledRow bs).isSome = true := by
    cases e <;> first | exact present | cases ordinary
  obtain ⟨⟨sub, ws⟩, eq⟩ := Option.isSome_iff_exists.mp someRow
  have all := ok.2
  unfold writesFromRows at all
  have here := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all b
    (List.mem_of_getElem? body)) n (List.mem_of_getElem? node)) e (List.mem_of_getLast? last)
  rw [eq] at here
  obtain ⟨row, found, both⟩ := (Option.any_eq_true _ _).mp here
  obtain ⟨exactRow, included⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨sub, ws, row, eq, found, Bool.and_eq_true_iff.mp exactRow, included⟩

end Kernel
