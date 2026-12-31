module

import all Init.Data.String.Defs
public import Whitefoot.ReadProgram.ScalarReading
public import Whitefoot.SafetyProof.MemberArguments
public import Whitefoot.SafetyProof.MemberLayers
public import Whitefoot.SafetyProof.MemberIntervals

@[expose] public section

namespace Kernel.MemberEntry

/-- Extract the result at a particular edge, including an edge with no
incoming state. The independent code retains the member's whole path. -/
theorem cleanEdge {src : Source} {prm : RowParams} {f : SourceFn} {m : SoloMember}
    {c : SrcCode (siteStateSetting src)} (ok : m.owesNothing prm src f c = true)
    {p : SPt} {st : Option (SiteState src)} {acts : List (Act (siteStateSetting src))}
    (mine : m.holds f.name p = true)
    (edge : (p, st, acts) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c))) :
    siteFaults (siteStateParams src prm) (siteDerivationFor src c) st acts = [] := by
  let faults := siteFaults (siteStateParams src prm) (siteDerivationFor src c) st acts
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro fault mem
  have bad : {point := p, fault} ∈ refusedAt p faults := List.mem_map.mpr ⟨fault, mem, rfl⟩
  have empty := List.isEmpty_iff.mp ok
  unfold SoloMember.unproved at empty
  simp only [List.append_eq_nil_iff] at empty
  have parts := List.map_eq_nil_iff.mp empty.1.2
  apply (List.not_mem_nil (a := p))
  rw [← parts]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨({point := p, fault} : SiteRejection), List.mem_append_left _
      (List.mem_flatMap.mpr ⟨(p,st,acts), edge, by simp only [mine, ↓reduceIte]; exact bad⟩), rfl⟩, mine⟩


private theorem acceptedWithFact {inv : Inventory} {bounds : List Bound}
    {ask : Rel → DerivedAs} {o : Kernel.Occurrence}
    (accepted : judgeOp17 inv bounds ask false o = .accept) (fact : Bool) :
    judgeOp17 inv bounds ask fact o = .accept := by
  cases fact
  · exact accepted
  unfold judgeOp17 at *
  split <;> try rfl
  rename_i x row ty selected
  rw [selected] at accepted
  simp only at accepted
  split <;> try rfl
  rename_i someOb
  rw [someOb] at accepted
  simp only at accepted
  have promote : occurrenceStands bounds ask false row o = .derived →
      occurrenceStands bounds ask true row o = .derived := by
    unfold occurrenceStands
    dsimp only
    split
    · split
      · exact id
      · simp [genericConvOpen]
    · unfold obligationStands
      split <;> simp
  cases h : occurrenceStands bounds ask false row o <;> rw [h] at accepted
  · rw [promote h]
  · cases accepted
  · cases accepted

theorem rowJudged {src : Source} {sp : SourceStateParams (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} {s : SiteState src} {r : String} {args : List String}
    (ok : siteRowFaults sp derive s r args = []) : judgeRowAct sp derive s r args = [] := by
  unfold siteRowFaults at ok
  split at ok
  · rename_i inv bounds o reading
    cases selected : o.op.select? inv bounds o.targs o.tys with
    | none => simp [selected] at ok
    | some pair =>
      obtain ⟨row, ty⟩ := pair
      simp only [selected, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at ok
      split at ok
      · rename_i accept
        unfold judgeRowAct
        rw [reading]
        simp only [selected]
        rw [acceptedWithFact accept]
      · exact ok
  · simp [judgeRowAct, *]
  · cases ok

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open StateProof

/-- An operation among the checked inputs of an actual transfer. -/
def rowInput {src : Source} (s : SiteState src) (acts : List (Act (siteStateSetting src)))
    (here : SiteState src) (r : String) (args : List String) : Prop :=
  ∃ name ty i, ((here, Act.row name r args ty), i) ∈
    (siteInputsFor s acts fun a => (a matches .row .. | .formRange .. | .slice ..) ||
      a.place?.any (fun p => !p.path.subscripts.isEmpty)).zipIdx

theorem cleanRow {src : Source} {prm : RowParams} {f : SourceFn} {m : SoloMember}
    {c : SrcCode (siteStateSetting src)} (ok : m.owesNothing prm src f c = true)
    {p : SPt} {s here : SiteState src} {acts : List (Act (siteStateSetting src))}
    {r : String} {args : List String}
    (mine : m.holds f.name p = true)
    (edge : (p, some s, acts) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c)))
    (input : rowInput s acts here r args) :
    judgeRowAct (siteStateParams src prm) (siteDerivationFor src c) here r args = [] := by
  obtain ⟨name, ty, i, listed⟩ := input
  have clean := cleanEdge ok mine edge
  apply rowJudged
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro fault mem
  apply List.not_mem_nil (a := fault)
  rw [← clean, siteFaults]
  exact List.mem_flatMap.mpr ⟨((here, .row name r args ty), i), listed, List.mem_append_right _ mem⟩

theorem occurrenceReading {src : Source} {here : SiteState src} {r : String}
    {args : List String} {raw : Kernel.Occurrence}
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? here r args = some raw) :
    siteRowReading src here r args =
      some (.occurrence (Inventory.of []) [] (withIntervals here args raw)) := by
  have other : (rowKeyParts r).1 ≠ "array_filled" := by
    intro eq
    have spelling := (readOccurrence_spec read).1
    rw [eq, show OpFamily.ofSpelling? "array_filled" = none by decide +kernel] at spelling
    cases spelling
  simp [siteRowReading, other, read]

theorem independentDomain {src : Source} {prm : RowParams} {f : SourceFn} {m : SoloMember}
    {c : SrcCode (siteStateSetting src)} (ok : m.owesNothing prm src f c = true)
    {p : SPt} {s here : SiteState src} {acts : List (Act (siteStateSetting src))}
    {r : String} {args : List String}
    (mine : m.holds f.name p = true)
    (edge : (p, some s, acts) ∈ siteEdges c (siteStatesOf c (siteDerivationFor src c)))
    (input : rowInput s acts here r args)
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation} {ws : List Owned}
    {raw : Kernel.Occurrence}
    (laws : StateLaws (siteStateSetting src))
    (sound : DerivesSound _ (siteDerivationFor src c))
    (wf : here.WellFormed = true) (cover : CoversUnder _ here a v) (fold : StoresFold a)
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? here r args = some raw)
    (len : args.length = ws.length)
    (held : ∀ u w, (u, w) ∈ args.zip ws → OperandHolds _ here v u (.owned w)) :
    raw.op.domainAt raw.targs ws ≠ some false := by
  have reading := occurrenceReading read
  apply intervalOccurrence_domain laws _ (ReadProgram.Laws.queries (siteInput src))
    wf cover fold read reading len held sound (cleanRow ok mine edge input)
  intro ty bits signed w ht hw
  cases ownedTy_some ht
  exact ChapterInput.typed_integer (I := siteInput src) hw

#print axioms independentDomain
end Kernel.MemberEntry

namespace Kernel.MemberEntry
open StateProof

/-- The relevant occurrence in the source walk. A proof, a selector,
a truth application or a propagating binding already requires the
full independent judgment. Otherwise retain the precise spelling. -/
def CheckedSyntax (ctx : MemberCtx) (r : String) : Prop :=
  ∃ pos n, (pos,n) ∈ ctx.nodes ∧
    ((isProofNode n.prod || ["psuffix", "truth_apply", "propagate_let_rhs"].contains n.prod) = true ∨
     (∃ op rest, n = .node "infix_tail" (op :: rest) ∧
       String.join (op.tokens.map (·.text)) = (rowKeyParts r).1) ∨
     n.prod = "call" ∧ resolveCall ctx.prm ctx.src n = .operation (rowKeyParts r).1)

theorem CheckedSyntax.total {ctx : MemberCtx} {r : String} (syntaxAt : CheckedSyntax ctx r)
    (shortcut : ctx.owesNothing = true) {o : Op}
    (spelling : OpFamily.ofSpelling? (rowKeyParts r).1 = some (.op o)) : o.isPartial = false := by
  obtain ⟨pos,n,mem,form⟩ := syntaxAt
  have h := List.all_eq_true.mp shortcut (pos,n) mem
  obtain ⟨both,call⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨plain,infixOk⟩ := Bool.and_eq_true_iff.mp both
  have total : opRowTotal [] (rowKeyParts r).1 [] = true := by
    rcases form with special | ⟨op,rest,rfl,eq⟩ | ⟨prod,found⟩
    · simp only [special, Bool.not_true, Bool.false_eq_true] at plain
    · rw [← eq]; exact infixOk
    · simp [prod,found] at call
      exact call.2
  unfold opRowTotal at total
  rw [spelling] at total
  cases o <;> first | rfl | cases total

/-- An operation before its domain check, with the operands named by
the independent transfer before its result is published. -/
structure OperationInput (ctx : MemberCtx) where
  point : SPt
  mine : ctx.member.holds ctx.f.name point = true
  start : SiteState ctx.src
  acts : List (Act (siteStateSetting ctx.src))
  edge : let c := soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])
         (point, some start, acts) ∈ siteEdges c (siteStatesOf c (siteDerivationFor ctx.src c))
  here : SiteState ctx.src
  r : String
  args : List String
  input : rowInput start acts here r args
  raw : Kernel.Occurrence
  ws : List Owned
  read : readOccurrence (σ := siteStateSetting ctx.src) MT.ownedTy? here r args = some raw
  len : args.length = ws.length
  syntaxAt : CheckedSyntax ctx r

/-- Only the state entering the particular operation needs a model.
The derivation and the interval enrichment use that same code. -/
def OperationInput.Interpreted {ctx : MemberCtx} (d : OperationInput ctx) (v : SValuation) : Prop :=
  let σ := siteStateSetting ctx.src
  let c := soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])
  StateLaws σ ∧
  DerivesSound σ (siteDerivationFor ctx.src c) ∧
  d.here.WellFormed = true ∧ ∃ a, CoversUnder σ d.here a v ∧ StoresFold a

theorem OperationInput.domain {ctx : MemberCtx} (d : OperationInput ctx)
    {v : SValuation} (model : ctx.owesNothing = false → d.Interpreted v)
    (held : ∀ u w, (u, w) ∈ d.args.zip d.ws → OperandHolds (siteStateSetting ctx.src) d.here v u (.owned w))
    (ok : ctx.proved = true) :
    d.raw.op.domainAt d.raw.targs d.ws ≠ some false := by
  by_cases free : ctx.owesNothing = true
  · exact domainAt_total (d.syntaxAt.total free (readOccurrence_spec d.read).1) _ _
  have owed := Bool.eq_false_iff.mpr free
  simp only [MemberCtx.proved, owed, Bool.and_false, Bool.false_or, Bool.and_eq_true] at ok
  obtain ⟨laws, sound, wf, a, cover, fold⟩ := model owed
  exact independentDomain ok.2 d.mine d.edge d.input laws sound wf cover fold
    d.read d.len held

#print axioms OperationInput.domain
end Kernel.MemberEntry
