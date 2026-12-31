import Whitefoot.SafetyProof.SupplySite
import Fixtures.ComparedCalls
import Whitefoot.DescribeProof.BoundEntry

/-! # The supplied append called through join (FN-4) -/

namespace ComparedCalls.BoundAppend

open Kernel Probe.Calls RelProbe StateProbe StateProof.ComparedCalls StateProof.SuppliedComparison

def layout : StateSetting :=
  { Grow.CheckedWindow.setting [] with
    measurePath := fun _ _ m => if m == "len" then some [Layout.len] else
      if m == "cap" then some [Layout.cap] else none
    rowWrites := fun _ => [
      ("destination", { path := [], selection := .window "free" }),
      ("destination", { path := [], selection := .measure "len" }),
      ("source", { path := [], selection := .window "filled" }),
      ("source", { path := [], selection := .measure "len" })] }

private def lengthOf (x : String) : Term := .measure (.deref (.name x)) "len"
private def beforeLength (x : String) : Term := .measure (.deref (.entry (.name x))) "len"

def signature : EntrySig layout :=
  let ps := [("destination", T.ref window), ("source", T.ref window)]
  { fn := "append", params := ps.map fun (x, t) => (x, t, true)
    ctx := { params := ps, written := ps.map Prod.fst }
    contract := {
      params := ps.map Prod.fst, result := "result"
      requires := [.rel (.cmp .le (lengthOf "source")
        (.sub (.measure (.deref (.name "destination")) "cap") (lengthOf "destination")))]
      ensures := [
        ⟨none, .rel (.cmp .ge (lengthOf "destination") (beforeLength "destination"))⟩,
        ⟨none, .rel (.cmp .ge (lengthOf "destination") (beforeLength "source"))⟩,
        ⟨none, .rel (.cmp .eq (lengthOf "source") (.lit 64 false 0))⟩] } }

def call : Realization FTy Nat :=
  { Grow.CheckedWindow.caller with
    states := fun _ _ => { Grow.CheckedWindow.atCall with
      resolve := fun p => some (.path ⟨p.root, p.steps.map fun s => match s with
        | .measure "cap" => .measure Layout.cap
        | .measure "len" => .measure Layout.len
        | .part w => .part .record w
        | _ => stepOf s⟩) } }

def values : List (RootEntry layout.toRelSetting) :=
  (suppliedArgs.take 2).map fun (x, h) => { name := x, root := rootOf x, held := h, ty := T.ref window }

def m := machine (held 1 0 [some 7, none])

theorem caller_judged : ArgumentsApart call m frame "main" 0 through joinBoundary suppliedArgs :=
  argumentsApart_of (by decide +kernel)

/-- A traversal inside a whole argument has support below the
formal's last step. The prefix test alone cannot find that place. -/
private def inside : ComparedPart :=
  { argument := "to", place := (pl "w").below [Layout.slots, 0], writes := false, support := true }

private def wholeWrite : CallEffect := ⟨0, ⟨true, loc "w"⟩, some []⟩

#guard (joinBoundary.substRow through.args).contains wholeWrite
#guard !chosenBy call m frame "main" 0 through joinBoundary inside wholeWrite

theorem no_prefix (n : Nat) (z : Sel)
    (at_ : call.selectedAt m frame "main" 0 (wholeWrite.access.path.upTo n) = some z) :
    z.storage ≠ inside.place := by
  have same : wholeWrite.access.path.upTo n = loc "w" := by
    cases n <;> rfl
  rw [same] at at_
  have eq : some (Sel.one (pl "w")) = some z := at_
  cases eq
  decide +kernel

theorem nested_support : Selection call m frame "main" 0 inside wholeWrite := by
  refine ⟨(fun h => nomatch h), fun _ => .inr ?_, (fun h => nomatch h)⟩
  exact ⟨.one (pl "w"), .inl ⟨rfl, rfl⟩, pl "w", List.mem_cons_self, rfl⟩

private def base (a : ComparedPart) : Place := ⟨a.place.root, []⟩

private def component (a : ComparedPart) : Nat :=
  if a.declared.any (fun d => d.selection == .measure "len") then Layout.len else Layout.slots

private instance (p : Place) (pre : Path) (i : Nat) (xs : Path) (a : ComparedPart) :
    Decidable (Branch p pre i xs a) := by
  unfold Branch
  split <;> infer_instance

def layoutCheck (a b : ComparedPart) : Bool :=
  if a.argument == b.argument && !a.descriptor && !b.descriptor && !a.contractRead && !b.contractRead &&
    (a.writes || b.writes) && !(a.declared.any fun x => b.declared.any fun y =>
      overlapAtEveryPosition x.declared y.declared) then
    decide (Branch (base a) [] (component a) [] a ∧ Branch (base a) [] (component b) [] b ∧
      component a ≠ component b)
  else true

section Transfer

variable {α β : Type} [DecidableEq α] [TypeSys α] [ContractReads β]
  (r : Realization α Nat) (input : Machine Nat) (actual formal : Boundary α β) (site : CallSite)

def selects (a : ComparedPart) (f : CallEffect) : Bool :=
  (!a.writes || (!a.support && f.access.write)) &&
    if a.support then r.standsAt input frame "main" 0 (f.access.path.upTo 0) &&
      (r.selectedAt input frame "main" 0 (f.access.path.upTo 0)).any (·.storage == a.place)
    else r.standsAt input frame "main" 0 f.access.path &&
      (r.selectedAt input frame "main" 0 f.access.path).any fun z => z.places.any (·.covers a.place)

private theorem any_true {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

omit [TypeSys α] in
private theorem selection {a : ComparedPart} {f : CallEffect} (h : selects r input a f = true) :
    Selection r input frame "main" 0 a f := by
  obtain ⟨write, at_⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun w => ?_, fun supp => ?_, fun terminal => ?_⟩
  · simpa [w] using write
  · rw [ite_eq_left supp] at at_
    obtain ⟨stands, sel⟩ := Bool.and_eq_true_iff.mp at_
    obtain ⟨z, hz, eq⟩ := any_true sel
    exact .inl ⟨0, z, stands, hz, eq_of_beq eq⟩
  · rw [ite_eq_right (by simp [terminal])] at at_
    obtain ⟨stands, sel⟩ := Bool.and_eq_true_iff.mp at_
    obtain ⟨z, hz, mem⟩ := any_true sel
    exact ⟨z, .inl ⟨stands, hz⟩, List.any_eq_true.mp mem⟩

def trace (a : ComparedPart) (e : CallEffect) : Bool :=
  (actual.params.findIdx? (·.name == a.argument) == some e.arg) &&
  (!a.writes || e.access.write) &&
  selects r input a e &&
  (if a.contractRead then decide (e ∈ footprint actual site.args)
   else decide (e ∈ actual.substRow site.args) &&
     a.declared.any fun d => e.declared.any (writtenAs d)) &&
  (formal.substRow site.args ++ footprint formal site.args).all fun f =>
    !covers e f || selects r input a f

theorem trace_sound {a : ComparedPart} {e : CallEffect} (h : trace r input actual formal site a e = true) :
    Origin actual site.args a e ∧ Selection r input frame "main" 0 a e ∧
      ∀ f, FromEffect actual formal site.args a e f → Selection r input frame "main" 0 a f := by
  obtain ⟨h, all⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, kind⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, observed⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨arg, write⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨⟨eq_of_beq arg, fun row => ?_, fun clause => ?_, fun w => ?_⟩, selection r input observed, fun f hf => ?_⟩
  · rw [ite_eq_right (by simp [row])] at kind
    obtain ⟨mem, rest⟩ := Bool.and_eq_true_iff.mp kind
    obtain ⟨d, hd, rest⟩ := any_true rest
    obtain ⟨ss, hs, ok⟩ := any_true rest
    exact ⟨of_decide_eq_true mem, d, ss, hd, hs, ok⟩
  · rw [ite_eq_left clause] at kind
    exact .inr (of_decide_eq_true kind)
  · simpa [w] using write
  · have mem : f ∈ formal.substRow site.args ++ footprint formal site.args := by
      cases c : a.contractRead with
      | true => exact (hf.clause c).2
      | false => exact List.mem_append_left _ (hf.row c).2.1
    have ok := List.all_eq_true.mp all f mem
    apply selection r input
    simpa only [hf.cover, Bool.not_true, Bool.false_or] using ok

end Transfer

private def capacity : ComparedPart :=
  { argument := "destination", place := (pl "w").below [Layout.cap], writes := false, contractRead := true }

private def measureEffect (name : String) : CallEffect :=
  ⟨0, ⟨false, { loc "w" with steps := [.measure name] }⟩, none⟩

#guard (footprint appendBoundary through.args).contains (measureEffect "len")
#guard trace call m appendBoundary joinBoundary through capacity (measureEffect "cap")
#guard !trace call m appendBoundary joinBoundary through capacity (measureEffect "len")

/- The populated source contributes a filled-slot write and a length
write. Its length word never appears as traversal support. -/
#guard (comparisonParts layout signature m.store values).any fun parts =>
  (parts.any fun a => a.argument == "source" && a.writes && a.place == (pl "v").below (Layout.slotPath 0)) &&
  (parts.any fun a => a.argument == "source" && a.writes && a.place == (pl "v").below [Layout.len]) &&
  !(parts.any fun a => a.argument == "source" && a.support && a.place == (pl "v").below [Layout.len])

theorem layout_sound {α β : Type} [TypeSys α] [ContractReads β]
    {actual formal : Boundary α β} {site : CallSite} {σ : StateSetting} {sig : EntrySig σ}
    {store : Store} {roots : List (RootEntry σ.toRelSetting)}
    (checked : (comparisonParts σ sig store roots).any
      (fun parts => parts.all fun a => parts.all (layoutCheck a)) = true) :
    DescribeProof.EntryArguments.InternalPairs actual formal site sig store roots := by
  intro parts eq a ha b hb same da db ca cb wr decl _ _ _ _ _ _
  rw [eq, Option.any_some] at checked
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb
  have writes := Bool.or_eq_true_iff.mpr wr
  unfold layoutCheck at ok
  rw [ite_eq_left (by simp [same, da, db, ca, cb, writes, decl])] at ok
  exact .inr ⟨base a, [], component a, component b, [], [], of_decide_eq_true ok⟩

theorem internal_pairs : DescribeProof.EntryArguments.InternalPairs appendBoundary joinBoundary through
    signature m.store values := layout_sound (by decide +kernel)

section Transfer

variable {α β : Type} [DecidableEq α] [TypeSys α] [ContractReads β]

def evidence (r : Realization α Nat) (input : Machine Nat) (actual formal : Boundary α β)
    (site : CallSite) (parts : List ComparedPart) : Bool :=
  parts.all fun a => a.descriptor ||
    (actual.substRow site.args ++ footprint actual site.args).any (trace r input actual formal site a)

theorem transferred {r : Realization α Nat} {input : Machine Nat} {actual formal : Boundary α β}
    {site : CallSite} {args : List (String × Held)} {σ : StateSetting} {sig : EntrySig σ}
    {store : Store} {roots : List (RootEntry σ.toRelSetting)}
    (judged : ArgumentsApart r input frame "main" 0 site formal args)
    (agreement : agrees actual formal site.args = true)
    (inside : DescribeProof.EntryArguments.InternalPairs actual formal site sig store roots)
    (h : (comparisonParts σ sig store roots).any (evidence r input actual formal site) = true) :
    comparedApart σ sig store roots = true := by
  obtain ⟨parts, eq, each⟩ := any_true h
  unfold comparedApart
  rw [eq]
  show ComparedPart.separated (parts ++ []) = true
  rw [List.append_nil]
  refine StateProof.SuppliedComparison.transfer (parts := parts) judged agreement ?_ (inside parts eq)
  intro a ha nd
  have traceExists := List.all_eq_true.mp each a ha
  rw [nd, Bool.false_or] at traceExists
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp traceExists
  exact ⟨e, trace_sound r input actual formal site he⟩

end Transfer

theorem entered : comparedApart layout signature m.store values = true :=
  transferred caller_judged refinement internal_pairs (by decide +kernel)

/-! ## The other internal pair, in insert_at

In a ring with head 2, length 1 and capacity 3 the filled slot is
physical slot 2 and the append slot wraps to 0. -/

private def nextWrite (p : Place) (i : Nat) : ComparedPart :=
  { slotWrite p i with declared := some { path := [], selection := .window "next" } }

theorem wrapped (p : Place) : DifferentBranches (slotWrite p 2) (nextWrite p 0) := by
  apply filled_next (p := p) (slot := Grow.CheckedWindow.around.slot 2 3)
    (n := 1) (c := 3) (i := 2) (j := 0) (xs := []) (ys := [])
  · intro i j hi hj eq
    change (2 + i) % 3 = (2 + j) % 3 at eq
    omega
  · decide +kernel
  · decide +kernel
  · exact ov_covers_refl _
  · exact ov_covers_refl _

#guard !(slotWrite (pl "w") 2).compatible (nextWrite (pl "w") 2)

/-! ## One caller, two bindings of the same written name -/

open Kernel.DescribeProof.EntryCalls

private def invocation (offset : Nat) : Tree :=
  .node "call" [.node "callee" [.leaf { shape := .lower, text := "join", start := offset, stop := offset + 4 }]]

private def callerFn : SourceFn :=
  { name := "joined", params := [], results := [],
    body := [.node "expr_stmt" [invocation 10], .node "expr_stmt" [invocation 40]] }

private def source : Source := { aliases := [], fns := [callerFn] }
private def point (i : Nat) : SourcePt := { fn := "joined", pos := [i] }

theorem occurrences (prm : RowParams) :
    AtToken prm source (point 0) 10 ["join"] ∧ AtToken prm source (point 1) 40 ["join"] := by
  constructor
  · exact ⟨callerFn, .node "expr_stmt" [invocation 10], .node "expr" [invocation 10],
      (invocation 10).kids, (invocation 10).kids.head!, Tok.mk .lower "join" 10 14, rfl, rfl,
      .inl ⟨.node "expr_stmt" [invocation 10], .inl ⟨rfl, rfl, rfl⟩, .alone rfl rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨callerFn, .node "expr_stmt" [invocation 40], .node "expr" [invocation 40],
      (invocation 40).kids, (invocation 40).kids.head!, Tok.mk .lower "join" 40 44, rfl, rfl,
      .inl ⟨.node "expr_stmt" [invocation 40], .inl ⟨rfl, rfl, rfl⟩, .alone rfl rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩

theorem first_offset (prm : RowParams) (k : Nat) : AtToken prm source (point 0) k ["join"] → k = 10 := by
  rintro ⟨f, s, e, ck, c, tok, hf, hs, placed, kids, found, head, start, _⟩
  have hf : some callerFn = some f := hf
  cases hf
  have hs : some (Tree.node "expr_stmt" [invocation 10]) = some s := hs
  cases hs
  rcases placed with ⟨s, rowed, callAt⟩ | ⟨_, _, _, stage, _⟩
  · rcases rowed with ⟨_, _, rfl⟩ | ⟨phase, _⟩
    · have eq : e = .node "expr" [invocation 10] := by
        exact rowCall_same (s := .node "expr_stmt" [invocation 10])
          (fun h => absurd (show "expr_stmt" = "let_stmt" from h) (by decide))
          callAt (.alone rfl rfl)
      subst e
      have ident : [invocation 10] = [Tree.node "call" ck] := kids
      unfold invocation at ident
      cases ident
      have idC : some (Tree.node "callee" [.leaf (Tok.mk .lower "join" 10 14)]) = some c := found
      cases idC
      have same : tok.start = 10 := by
        have idT : some (Tok.mk .lower "join" 10 14) = some tok := head
        cases idT
        rfl
      exact start.symm.trans same
    · cases phase
  · cases stage

/-- Both token offsets exist in the lookup table. The second target
cannot be used as the first call's actual, even under the same spelling. -/
theorem other_binding (prm : RowParams) (a b : CallTarget)
    (first : prm.target "joined" 10 = some a) (second : prm.target "joined" 40 = some b)
    (different : a.name ≠ b.name) :
    (∃ k, AtToken prm source (point 1) k ["join"] ∧ prm.target (point 1).fn k = some b) ∧
    ¬ ∃ k, AtToken prm source (point 0) k ["join"] ∧ prm.target (point 0).fn k = some b := by
  refine ⟨⟨40, (occurrences prm).2, second⟩, ?_⟩
  rintro ⟨k, at_, found⟩
  rw [first_offset prm k at_] at found
  exact different (congrArg CallTarget.name (Option.some.inj (first.symm.trans found)))

/-- Even the identical instance, arguments and call information cannot
justify exchanging token offsets or evaluation prefixes. -/
theorem same_instance (base : RowParams) (entry : SourcePt) (info : CallInfo layout)
    (named : info.callee = "append#2") :
    let target : CallTarget :=
      { name := "append#2", params := [], copy := true, kind := .supplied entry }
    let prm := { base with target := fun _ k => if k == 10 || k == 40 then some target else none }
    let later : List (Act layout) := [.read "x" "second" []]
    let calls := [(SPt.of (point 0), [], info), (SPt.of (point 1), later, info)]
    let at_ := fun i k acts => SuppliedOrigin.Occurrence prm source calls (point i) k ["join"] target entry acts info
    at_ 0 10 [] ∧ at_ 1 40 later ∧ ¬ at_ 0 40 [] ∧ ¬ at_ 0 10 later := by
  intro target prm later calls at_
  refine ⟨⟨(occurrences prm).1, rfl, rfl, named.symm, List.mem_cons_self⟩,
    ⟨(occurrences prm).2, rfl, rfl, named.symm, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_, ?_⟩
  · intro bad
    exact (by decide : (40 : Nat) ≠ 10) (first_offset prm 40 bad.token)
  · intro bad
    rcases List.mem_cons.mp bad.listed with eq | rest
    · have nil_ : later = [] := congrArg (fun x => x.2.1) eq
      exact List.cons_ne_nil _ _ nil_
    · have eq := List.mem_singleton.mp rest
      have pos : [0] = [1] := congrArg (fun x => x.1.pos) eq
      cases pos

#print axioms SuppliedOrigin.ordinarySite

theorem binding : SuppliedBinding ["join"] "append#2" through appendBoundary joinBoundary :=
  ⟨rfl, refinement⟩

theorem direct : SuppliedBinding ["append"] "append#2" { through with callee := "append#2" }
    appendBoundary appendBoundary := by simp [SuppliedBinding]

theorem wrong_direct : ¬ SuppliedBinding ["append"] "append#2" { through with callee := "append#2" }
    appendBoundary joinBoundary := by
  intro h
  have eq : joinBoundary = appendBoundary := h
  exact absurd (congrArg (fun b => b.params.map (·.name)) eq) (by decide +kernel)

end ComparedCalls.BoundAppend
