module

public import Whitefoot.TypeProof.ApplicationChecks

/-! # Kinds and scope of the arguments a declaration writes

`ArgumentsPass` leaves every declaration of the unit with no argument
report. A kind mismatch at a written application has a report at the
application, or at the declaration that supplied it, so no mismatch
remains. Parameters in an expansion come from the writer's own header,
or from a binding, whose header the scope premise leaves empty.

`kindChecks_of` assembles `KindChecks` from the statements below. -/

@[expose] public section


namespace Kernel.L3

open ApplicationReports
open Modules (Site TyW)

theorem not_cites {s : Site} {rule : String} {k : Nat} : ¬ Cites [] s rule k := by
  rintro ⟨_, h⟩
  cases h

/-- A declaration of the unit has no argument report. -/
theorem clean_of {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p) :
    argumentFaults sc = [] := by
  obtain ⟨hm, hd⟩ := v.moduleDecl
  have h := ((pass sc.m hm).2.2 sc.f sc.d hd).2.2
  have eq : argumentFaults sc = argumentFaults (NameScope.of sc.pr sc.l3 sc.p sc.m sc.f sc.d) :=
    congrArg argumentFaults v.original
  rw [eq]
  exact h

/-! ## The check at one node -/

/-- The scope check `fullArgument` makes at a leaf. -/
def paramIn (ks : List Kind) : Argument → Bool
  | .typeParam j => (ordinal? ks .ty j).isSome
  | .fnParam j => (ordinal? ks .fn j).isSome
  | .constant c => constInScope (ks.count .const) c
  | _ => true

/-- The check `fullArgument` makes at one node, apart from its children. -/
def NodeOk (sc : NameScope) (ks : List Kind) : Argument → Prop
  | .nominal id ys => fitsNominal sc id ys = true
  | .function r ys => functionHeader sc r = some (ys.map Argument.kind)
  | b => paramIn ks b = true

mutual
theorem full_of (sc : NameScope) (ks : List Kind) : ∀ a : Argument,
    (∀ b, Subterm a b → NodeOk sc ks b) → fullArgument sc ks a = true
  | .nominal id ys, h => by
    have top : fitsNominal sc id ys = true := h _ (.self _)
    rw [fullArgument, top, Bool.true_and]
    exact fullList_of sc ks ys fun x hx b hb => h b (.nominal _ _ _ _ hx hb)
  | .function r ys, h => by
    have top : functionHeader sc r = some (ys.map Argument.kind) := h _ (.self _)
    rw [fullArgument, top, beq_self_eq_true, Bool.true_and]
    exact fullList_of sc ks ys fun x hx b hb => h b (.function _ _ _ _ hx hb)
  | .typeParam j, h => by simpa [fullArgument, NodeOk, paramIn] using h _ (.self _)
  | .fnParam j, h => by simpa [fullArgument, NodeOk, paramIn] using h _ (.self _)
  | .constant c, h => by simpa [fullArgument, NodeOk, paramIn] using h _ (.self _)
  | .int .., _ => by simp [fullArgument]
  | .float _, _ => by simp [fullArgument]
  | .unit, _ => by simp [fullArgument]

theorem fullList_of (sc : NameScope) (ks : List Kind) : ∀ xs : List Argument,
    (∀ x ∈ xs, ∀ b, Subterm x b → NodeOk sc ks b) → fullList sc ks xs = true
  | [], _ => by simp [fullList]
  | x :: xs, h => by
    rw [fullList, full_of sc ks x (h x List.mem_cons_self), Bool.true_and]
    exact fullList_of sc ks xs fun y hy => h y (List.mem_cons_of_mem _ hy)
end

/-! ## The statements `KindChecks` is assembled from -/

/-- Every nominal a use holds fits its declaration's header. -/
def UseNominals (sc : NameScope) : Prop :=
  InterfacesRecorded sc.p → ∀ s a, Use sc s a → ∀ id xs, Subterm a (.nominal id xs) →
    fitsNominal sc id xs = true

/-- Every function an argument use holds takes arguments of its header's
kinds. A call's callee is compared with its direct header instead. -/
def UseFunctions (sc : NameScope) : Prop :=
  CompleteRecords sc.p → ∀ s a, ArgumentUse sc s a → ∀ r xs ks, Subterm a (.function r xs) →
    functionHeader sc r = some ks → xs.map Argument.kind = ks

/-- Below its callee, a call's arguments hold functions as an argument
use does. -/
def CallFunctions (sc : NameScope) : Prop :=
  CompleteRecords sc.p → ∀ s f ys, Call sc s (.function f ys) → ∀ y ∈ ys, ∀ r xs ks,
    Subterm y (.function r xs) → functionHeader sc r = some ks → xs.map Argument.kind = ks

/-- An expansion in the writer's scope names only the writer's
parameters: a binding's scope supplies none. -/
def ExpandParams (sc : NameScope) : Prop :=
  BindingHeadersEmpty sc.p → ∀ pt s ws xs, Expands sc pt s ws xs →
    ∀ x ∈ xs, ∀ b, Subterm x b → paramIn (header sc) b = true

/-- A use names only the writer's parameters, a forwarded member's too. -/
def UseParams (sc : NameScope) : Prop :=
  ∀ s a, Use sc s a → UseBindings sc s a → ∀ b, Subterm a b → paramIn (header sc) b = true

def DirectKinds (sc : NameScope) : Prop :=
  ∀ s r xs ks, Call sc s (.function r xs) → directHeader sc r = some ks →
    xs.map Argument.kind = ks

def UseTypes (sc : NameScope) : Prop :=
  ∀ s a, Use sc s a → UseBindings sc s a →
    ∀ b, Subterm a b → ∀ t, typePart b = some t →
      ArgumentType (Inventory.ofProgram sc.pr sc.l3 sc.p) (boundsOf sc sc.d)
        ((header sc).count .const) t

/-- The nominal and function nodes of an argument fit their headers. -/
def ArgOk (sc : NameScope) (a : Argument) : Prop :=
  (∀ id ys, Subterm a (.nominal id ys) → fitsNominal sc id ys = true) ∧
  ∀ r ys ks, Subterm a (.function r ys) → functionHeader sc r = some ks →
    ys.map Argument.kind = ks

/-- The arguments a binding's own application supplies fit their headers. -/
def BindingItemsOk (sc : NameScope) : Prop :=
  InterfacesRecorded sc.p → CompleteRecords sc.p →
    ∀ q items, sc.d.bindsTo = some (q, items) → ∀ dst xs, BindingResult sc q items dst xs →
      ∀ x ∈ xs, ArgOk sc x

/-! ## Assembly -/

section
variable {sc : NameScope}

theorem nodeOk_of {a} (ok : ArgOk sc a) (heads : FunctionHeaders sc a)
    (params : ∀ b, Subterm a b → paramIn (header sc) b = true) :
    ∀ b, Subterm a b → NodeOk sc (header sc) b := by
  intro b sub
  cases b with
  | nominal id ys => exact ok.1 id ys sub
  | function r ys =>
    obtain ⟨ks, hk⟩ := Option.isSome_iff_exists.mp (heads r ys sub)
    show functionHeader sc r = some (ys.map Argument.kind)
    rw [hk, ok.2 r ys ks sub hk]
  | _ => exact params _ sub

theorem argOk_of (nominals : UseNominals sc) (functions : UseFunctions sc)
    (interfaces : InterfacesRecorded sc.p) (records : CompleteRecords sc.p) {s a}
    (used : ArgumentUse sc s a) : ArgOk sc a :=
  ⟨nominals interfaces s a (.inr used), functions records s a used⟩

theorem childOk_of (nominals : UseNominals sc) (calls : CallFunctions sc)
    (interfaces : InterfacesRecorded sc.p) (records : CompleteRecords sc.p) {s f ys}
    (call : Call sc s (.function f ys)) {y} (hy : y ∈ ys) : ArgOk sc y :=
  ⟨fun id zs sub => nominals interfaces s _ (.inl call) id zs (.function _ _ _ _ hy sub),
    calls records s f ys call y hy⟩

theorem call_shape {s a} (call : Call sc s a) :
    (∃ r xs, a = .function r xs) ∨ ∃ k, a = .fnParam k := by
  obtain ⟨i, c, _, _, target⟩ := call
  simp only [TargetOf] at target
  split at target
  · obtain ⟨k, _, rfl⟩ := target
    exact .inr ⟨k, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := target
    exact .inr ⟨_, rfl⟩
  · obtain ⟨args, _, rfl⟩ := target
    exact .inl ⟨_, _, rfl⟩
  · obtain ⟨_, args, _, rfl⟩ := target
    exact .inl ⟨_, _, rfl⟩
  · exact target.elim

theorem uses_of (nominals : UseNominals sc) (functions : UseFunctions sc)
    (calls : CallFunctions sc) (params : UseParams sc) (direct : DirectKinds sc)
    (types : UseTypes sc) : UseChecks sc where
  nominalKinds := nominals
  directKinds := direct
  argumentKinds := functions
  call s a call bound heads := by
    rcases call_shape call with ⟨r, xs, rfl⟩ | ⟨k, rfl⟩
    · have known : (directHeader sc r).isSome = true := by
        have h := heads r xs (.self _)
        cases r with
        | prel n =>
          simp only [directHeader]
          split
          · rfl
          · exact h
        | decl => exact h
      obtain ⟨ks, hk⟩ := Option.isSome_iff_exists.mp known
      have kinds := direct s r xs ks call hk
      rw [fullCall, hk, kinds, beq_self_eq_true, Bool.true_and]
      exact fullList_of sc _ xs fun x hx b hb =>
        nodeOk_of (childOk_of nominals calls bound.interfaces bound.records call hx)
          (fun r' ys sub => heads r' ys (.function _ _ _ _ hx sub))
          (fun b' sub => params s _ (.inl call) bound b' (.function _ _ _ _ hx sub)) b hb
    · rw [fullCall]
      apply full_of
      intro b sub
      cases sub
      exact params s _ (.inl call) bound _ (.self _)
  argument s a used bound heads :=
    full_of sc _ a (nodeOk_of (argOk_of nominals functions bound.interfaces bound.records used) heads
      (params s a (.inr used) bound))
  projection s a used bound := by
    intro b sub
    have ok := params s a (.inr used) bound
    cases b with
    | nominal id ys => exact nominals bound.interfaces s a (.inr used) id ys sub
    | function => trivial
    | typeParam j => simpa [fullArgument, paramIn] using ok _ sub
    | fnParam j => simpa [fullArgument, paramIn] using ok _ sub
    | constant c => simpa [fullArgument, paramIn] using ok _ sub
    | _ => simp [fullArgument]
  projectedType := types

theorem kindChecks_of (reports : ApplicationReports sc) (clean : argumentFaults sc = [])
    (nominals : UseNominals sc) (functions : UseFunctions sc) (calls : CallFunctions sc)
    (expand : ExpandParams sc) (params : UseParams sc) (direct : DirectKinds sc)
    (types : UseTypes sc) (items : BindingItemsOk sc) : KindChecks sc where
  binding q items' head dst xs read := by
    refine ⟨?_, ?_⟩
    · apply Classical.byContradiction
      intro wrong
      have c := reports.binding q items' head dst xs read wrong
      rw [clean] at c
      exact not_cites c
    · intro interfaces records heads
      apply fullList_of
      intro x hx b hb
      exact nodeOk_of (items interfaces records q items' head dst xs read x hx)
        (fun r ys sub => heads x hx r ys sub) (expand records.bindingHeaders _ _ _ _ read.2 x hx) b hb
  initializer c mem id xs read := by
    have used : ArgumentUse sc c.site (.nominal id xs) :=
      .inr (.inr ⟨id, xs, ⟨none, c, .inr ⟨rfl, mem⟩, rfl, read.1, read.2⟩, rfl⟩)
    refine ⟨fun interfaces => ?_, ?_⟩
    · have fits := nominals interfaces _ _ (.inr used) id xs (.self _)
      obtain ⟨expected, hk, ok⟩ : ∃ e, nominalHeader sc id = some e ∧
          (xs.map Argument.kind == e || (xs.map Argument.kind ++ [.const] == e &&
            hasRuntimeCapacity id)) = true := by
        unfold fitsNominal at fits
        cases h : nominalHeader sc id with
        | none => rw [h] at fits; cases fits
        | some e => rw [h] at fits; exact ⟨e, rfl, fits⟩
      by_cases same : xs.map Argument.kind = expected
      · rw [hk, same]
      · have bad := (reports.initializer c mem).2 id xs expected read hk same
        rw [clean] at bad
        exact (not_cites bad).elim
    · intro interfaces records heads
      apply fullList_of
      intro x hx b hb
      have sub : Subterm (.nominal id xs) b := .nominal _ _ _ _ hx hb
      have ok := nodeOk_of (argOk_of nominals functions interfaces records used)
        (fun r ys s' => by
          cases s' with
          | nominal _ _ y _ hy inner => exact heads y hy r ys inner)
        (fun b' sub' => by
          cases sub' with
          | self => simp [paramIn]
          | nominal _ _ y _ hy inner => exact expand records.bindingHeaders _ _ _ _ read.2 y hy _ inner)
      exact ok b sub
  uses := uses_of nominals functions calls params direct types

end

/-! ## Nominals -/

/-- Every nominal a use holds names a declaration with a header. -/
def UseHeaders (sc : NameScope) : Prop :=
  ∀ s a, Use sc s a → ∀ id xs, Subterm a (.nominal id xs) → (nominalHeader sc id).isSome = true

/-- A mismatch has a report at the construction or at its supplier, a
declaration of the unit of the same program, whose reports are empty. -/
theorem useNominals_of {sc : NameScope} (v : InRecord sc) (pass : ArgumentsPass sc.pr sc.l3 sc.p)
    (headers : UseHeaders sc) : UseNominals sc := by
  intro _ s a used id xs sub
  cases fits : fitsNominal sc id xs with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨u, unit⟩ := v.selected
    have known := headers s a used id xs sub
    obtain ⟨ks, hk⟩ := Option.isSome_iff_exists.mp known
    rcases coverage_of (outer argumentEncoding unit) used sub known fits with ⟨_, _, c⟩ | ⟨sel, use⟩
    · rw [clean_of v pass] at c
      exact not_cites c
    · obtain ⟨out, _, _, _, _, report, record, kin⟩ :=
        originsRecorded argumentEncoding argumentSubstitution v use hk fits
      have pass' : ArgumentsPass out.sc.pr out.sc.l3 out.sc.p := by
        rw [kin.1, kin.2.1, kin.2.2]
        exact pass
      have bad := report.reported
      rw [clean_of record pass'] at bad
      cases bad

end Kernel.L3
