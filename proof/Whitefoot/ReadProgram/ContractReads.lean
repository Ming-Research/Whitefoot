module

public import Whitefoot.ContractReadsProof
public import Whitefoot.ReadProgram.CarrierLaws
public import Whitefoot.ReadProgram.NamesProof
public import Whitefoot.ReadProgram.ParameterRanges

/-!
# Chapter 9 compares what the states read of a program's contracts (EFF-5, REL-3)

A function's boundary and its signature take their clauses from one contract of its
callable, read in one setting. So a write that spares what chapter 9 compares of the
contract, and of the invariants the parameters' types carry, spares what a state reads
(`contract_compared`).
-/

@[expose] public section


namespace Kernel.ReadProgram.Declarations.Contracts

open ContractReadsProof
open Modules (Inst)

/-! ## One setting -/

/-- Chapter 9 reads a contract in the setting of the states. -/
theorem settings (b : Built) (o : Outer) (prm : RowParams) :
    b.contractSetting = (chapterInput b o prm).chapterSetting.toRelSetting := by
  have e : b.carrying.carries = fun t : MT => ((chapterInput b o prm).chapterSetting.carries t : List (Lifted MT)) :=
    (funext (carries b o prm)).symm
  exact congrArg (fun k : MT → List (Lifted MT) =>
    ({ b.relationInput.relSetting with Carried := Lifted MT, carries := k } : RelSetting)) e

private theorem contract_setting (b : Parts) (c : Callable) {σ τ : RelSetting} (e : σ = τ)
    {f : MT → Option σ.Ty} {g : MT → Option τ.Ty} (h : HEq f g) : c.contract b σ f = c.contract b τ g := by
  subst e
  cases h
  rfl

/-! ## The clauses of the two readings -/

/-- The names of a contract that stand for a value fixed at the call. -/
def fixedNames (b : Built) (c : Callable) : List String :=
  ((c.params.filter fun x => !x.2.isRef).map (·.1)) ++ b.constantNames

/-- The parameters of either range-reference kind. -/
def runNames (c : Callable) : List String := (c.params.filter fun x => x.2 matches .ref (.run ..)).map (·.1)

def requireClause (b : Built) (c : Callable) (stated : Stated) : RelClause :=
  { requirement := true, stated, closed := fixedNames b c, runs := runNames c }

def ensureClause (b : Built) (c : Callable) (result : String) (e : Ensures) : RelClause :=
  { requirement := false, stated := (e.atResult result).1, results := [result], closed := fixedNames b c,
    runs := runNames c }

theorem boundaryClauses {b : Built} {c : Callable} {bd : Boundary Ty RelClause} (h : b.boundary? c = some bd) :
    ∃ k, c.contract b.parts b.contractSetting some = some k ∧ bd.supplied = !c.bodied ∧
      bd.requires = k.requires.map (requireClause b c) ∧ bd.ensures = k.ensures.map (ensureClause b c k.result) := by
  unfold Built.boundary? Callable.boundary at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨k, hk, rfl, rfl, rfl⟩

theorem signatureClauses {b : Built} {o : Outer} {J : ChapterInput} {c : Callable} {s : EntrySig J.chapterSetting}
    (h : signatureOf b o J.chapterSetting some c = some s) :
    c.contract b.parts J.chapterSetting.toRelSetting some = some s.contract ∧
      s.ranges = (c.tree.map writtenRanges).getD [] := by
  unfold signatureOf at h
  obtain ⟨d, decl, h⟩ := Option.bind_eq_some_iff.mp h
  unfold declaredOf at decl
  obtain ⟨_, _, decl⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨k, hk, decl⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨_, _, decl⟩ := Option.bind_eq_some_iff.mp decl
  cases decl
  cases h
  exact ⟨hk, rfl⟩

theorem contract_result {b : Parts} {c : Callable} {σ : RelSetting} {toTy : MT → Option σ.Ty} {k : Contract}
    (h : c.contract b σ toTy = some k) : k.result = (c.result b).1 := by
  unfold Callable.contract at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rfl

/-! ## The names of constants and of a result -/

theorem constant_known {cs : List ConstEntry} {x : String} (h : x ∈ cs.map (constantName ·.id)) :
    (constantTable cs x).isSome = true := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  unfold constantTable constantNamed
  rw [Option.isSome_map]
  exact List.find?_isSome.mpr ⟨c, hc, beq_self_eq_true _⟩

private theorem constant_list (c : ConstId) (i : Inst) : constantName c ≠ listName (ReadRecords.instanceName i) := by
  intro e
  have chars := congrArg String.toList e
  obtain ⟨x, rest, form, which⟩ := instance_second i
  rw [listName, String.toList_append, constantName_chars, ReadRecords.instanceName_chars, form] at chars
  cases c <;> simp only [List.cons_append, List.cons.injEq, true_and] at chars <;>
    rcases which with rfl | rfl <;> exact absurd chars.1 (by decide)

/-- The name of several results is no constant's. -/
theorem constantName_results (c : ConstId) (b : Parts) (i : Inst) : constantName c ≠ listName (b.name i) := by
  unfold Parts.name
  split
  · unfold ReadRecords.unitName
    split
    · refine constantName_apart c ?_
      rw [listName, String.toList_append]
      decide
    · exact constant_list c i
  · exact constant_list c i

private theorem ident_written {x : String} (h : L3.SourceRecord.token [.ident] x = true) :
    L3.SourceRecord.token [.ident, .typeid, .opname] x = true := by
  unfold L3.SourceRecord.token at h ⊢
  split at h <;> simp_all

theorem result_apart {g : Given} {p : SourceProgram} {t : Tree} (mem : t ∈ (builtOf g p).source.decls)
    (fn : t.prod = "fn_decl") {c : Callable} (found : (builtOf g p).callable? (readFn t).name = some c) :
    (c.result (builtOf g p).parts).1 ∉ (builtOf g p).constantNames := by
  intro listed
  obtain ⟨k, _, e⟩ := List.mem_map.mp listed
  obtain ⟨c', hc, _, _, _, m, file, d, _, defn, _, _, rs⟩ := callable mem fn
  cases Option.some.inj (hc.symm.trans found)
  have info : d ∈ ((ReadRecords.readProgram p).view file).decls ∧ d.kind = .func := by
    cases e : c.inst.fn with
    | prel => rw [e] at defn; contradiction
    | decl =>
      rw [e] at defn
      obtain ⟨_, _, hd, _, kind, _⟩ := L3.definitionRecord defn
      exact ⟨hd, kind⟩
  obtain ⟨n, _, good, _, _, data⟩ := recordOrigin info.1
  obtain ⟨prod, w, outer, _, results, _⟩ := data info.2
  have signed := (ReadRecords.readSignature_ok (cls := .header) (w := w) (outer := outer) good (.inl prod)).signature
  have idents := List.all_eq_true.mp (Bool.and_eq_true_iff.mp signed).1
  unfold Callable.result at e
  split at e
  · rename_i r one
    have inside : r.1 ∈ c.results.map Prod.fst := by
      rw [one]
      exact List.mem_cons_self
    rw [rs, results] at inside
    obtain ⟨q, hq, name⟩ := List.mem_map.mp inside
    have ident := ident_written (idents q (List.mem_append_right _ hq))
    rw [name] at ident
    exact constantName_written _ ident e
  · have name := (callableOf (callable_mem found).1).1
    have e : constantName k.id = listName c.name := e
    rw [name] at e
    exact constantName_results _ _ _ e

/-! ## Where the written context puts an invariant -/

theorem written_positions {σ : RelSetting} {params : List (String × σ.Ty)} {written : List String} {x : String}
    {c : σ.Carried} {k : PlaceKind} (h : (x, c, k) ∈ invariantPositions σ { params, written }) :
    ∃ ty, (x, ty) ∈ params ∧
      (k = .requirement ∧ c ∈ σ.carries ty ++ ((σ.referent ty).map σ.carries).getD [] ∨
        k = .postcondition ∧ written.contains x = true ∧ c ∈ ((σ.referent ty).map σ.carries).getD []) := by
  unfold invariantPositions at h
  simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨y, ty⟩, hy, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, hc, e⟩ := List.mem_map.mp h
    cases e
    exact ⟨ty, hy, .inl ⟨rfl, hc⟩⟩
  · obtain ⟨⟨y, ty⟩, hy, h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · rename_i writes
      obtain ⟨_, hc, e⟩ := List.mem_map.mp h
      cases e
      exact ⟨ty, hy, .inr ⟨rfl, writes, hc⟩⟩
    · cases h

/-! ## A formed signature -/

/-- What acceptance leaves of a signature's parameters: distinct names, and an element
type for each that the source writes over a run. -/
theorem formed_parts {σ : StateSetting} {s : EntrySig σ} (h : s.formed = true) :
    (s.params.map (·.1)).Nodup ∧ ∀ r ∈ s.ranges, ∃ y ∈ s.params, y.1 = r.1 ∧
      ((σ.referent y.2.1).bind σ.element).isSome = true := by
  unfold EntrySig.formed at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, distinct⟩, _⟩, _⟩, _⟩, runs⟩ := h
  refine ⟨(List.nodup_append.mp (of_decide_eq_true distinct)).1, fun r hr => ?_⟩
  obtain ⟨y, hy, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp runs r hr)
  obtain ⟨name, element⟩ := Bool.and_eq_true_iff.mp e
  exact ⟨y, (List.mem_filter.mp hy).1, eq_of_beq name, element⟩

/-- The signature has the callable's names, at every setting. -/
theorem signatureNames {b : Built} {o : Outer} {J : ChapterInput} {c : Callable} {s : EntrySig J.chapterSetting}
    (h : signatureOf b o J.chapterSetting some c = some s) : s.params.map (·.1) = c.params.map Prod.fst := by
  have plain : ∀ xs : List (String × MT), (xs.map fun x => (x.1, x.2, x.2.isRef)).map
      (fun y : String × MT × Bool => y.1) = xs.map Prod.fst := fun xs => by
    rw [List.map_map]
    rfl
  have same := congrArg (fun l : List (String × J.chapterSetting.Ty × Bool) => l.map (·.1)) (signatureParams h).2
  exact same.trans (plain c.params)

/-! ## The invariants at a reference parameter -/

private theorem through_referent {σ : RelSetting} {ty rty : σ.Ty} (h : σ.referent ty = some rty) :
    ((σ.referent ty).map σ.carries).getD [] = σ.carries rty := by
  rw [h]
  rfl

/-- An invariant of the written context at a reference parameter is one that the
referent's type carries. -/
theorem carried_parameter {b : Built} {o : Outer} {J : ChapterInput} {c : Callable} {s : EntrySig J.chapterSetting}
    {bd : Boundary Ty RelClause} (sig : signatureOf b o J.chapterSetting some c = some s)
    (boundary : b.boundary? c = some bd) (none_ : ∀ k, J.chapterSetting.carries (MT.ref k) = [])
    {written : List String} {x : String} {carried : J.chapterSetting.Carried} {kind : PlaceKind}
    (refs : ∀ y ∈ s.params, y.1 = x → y.2.2 = true)
    (hp : (x, carried, kind) ∈ invariantPositions J.chapterSetting.toRelSetting
      { params := s.params.map fun q => (q.1, q.2.1), written }) :
    ∃ q ∈ bd.params, q.name = x ∧ (q.mode != .owned) = true ∧
      carried ∈ J.chapterSetting.carries (MT.owned q.type) ∧
      (kind = .requirement ∨ kind = .postcondition ∧ written.contains x = true) := by
  obtain ⟨ty, hty, place⟩ := written_positions hp
  obtain ⟨z, hz, e⟩ := List.mem_map.mp hty
  have byName : z.1 = x := congrArg Prod.fst e
  have byType : z.2.1 = ty := congrArg Prod.snd e
  have marked := refs z hz byName
  rw [(signatureParams sig).2] at hz
  obtain ⟨⟨y, u⟩, hy, e⟩ := List.mem_map.mp hz
  have isRef : u.isRef = true := (congrArg (·.2.2) e).trans marked
  have sameName : y = x := (congrArg (·.1) e).trans byName
  have sameType : u = ty := (congrArg (·.2.1) e).trans byType
  clear e byName byType marked hz hty
  subst sameName sameType
  obtain ⟨j, atC⟩ := List.mem_iff_getElem?.mp hy
  obtain ⟨q, atQ, name, passed⟩ := ((boundaryParams boundary).2 j).2 _ _ atC
  have mode : (q.mode != .owned) = true := passed.isRef.trans isRef
  have refers := passed.type J
  rw [isRef] at refers
  have refers : J.chapterSetting.referent u = some (MT.owned q.type) := refers
  have empty : J.chapterSetting.carries u = [] := by
    cases u with
    | ref k => exact none_ k
    | owned => cases isRef
    | unread => cases passed
  rw [through_referent refers, empty, List.nil_append] at place
  refine ⟨q, List.mem_of_getElem? atQ, name, mode, ?_, ?_⟩
  · rcases place with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact h
  · exact place.imp And.left fun h => ⟨h.1, h.2.1⟩

/-- Chapter 9 compares each read of an invariant that a reference parameter's type
carries, where the invariant is asked. -/
theorem asked_read {b : Built} {bd : Boundary Ty RelClause} {q : BoundaryParam Ty} (hq : q ∈ bd.params)
    (mode : (q.mode != .owned) = true) {c : Lifted MT} (carried : c ∈ b.carrying.carries (.owned q.type)) {req : Bool}
    (asks : req = true ∨ bd.supplied = false ∧
      (bd.row.any fun e => e.cat == .writes && e.root == q.name) = true) {r : FootRead}
    (hr : r ∈ c.reads b.constantNames (q.type matches .run ..) q.name req) :
    letI := b.typeSys
    r ∈ bd.invariantReads req := by
  letI := b.typeSys
  have asks : (q.mode != .owned && (req || (!bd.supplied && bd.row.any fun e =>
      e.cat == .writes && e.root == q.name))) = true := by
    rw [mode, Bool.true_and]
    rcases asks with rfl | ⟨supplied, row⟩
    · rfl
    · rw [supplied, row]
      exact Bool.or_true _
  refine List.mem_flatMap.mpr ⟨q, hq, ?_⟩
  change r ∈ (if (q.mode != .owned && (req || (!bd.supplied && bd.row.any fun e =>
      e.cat == .writes && e.root == q.name))) = true then TypeSys.invariantReads q.type q.name req else [])
  rw [ite_eq_left asks]
  exact List.mem_flatMap.mpr ⟨c, carried, hr⟩

private theorem row_written {bd : Boundary Ty RelClause} {t : Tree} {x : String}
    (row : bd.rowEntries .writes = writtenEffects t "writes")
    (h : ((writtenEffects t "writes").map (·.1)).contains x = true) :
    (bd.row.any fun e => e.cat == .writes && e.root == x) = true := by
  have writes := List.contains_iff_mem.mp h
  rw [← row] at writes
  obtain ⟨_, listed, root⟩ := List.mem_map.mp writes
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp listed
  obtain ⟨he, cat⟩ := List.mem_filter.mp he
  exact List.any_eq_true.mpr ⟨e, he, Bool.and_eq_true_iff.mpr ⟨cat, beq_iff_eq.mpr root⟩⟩

private theorem run_named {ps : List (BoundaryParam Ty)} (nd : (ps.map BoundaryParam.name).Nodup) (run : Ty → Bool)
    {q : BoundaryParam Ty} (hq : q ∈ ps) : (ps.any fun r => r.name == q.name && run r.type) = run q.type := by
  cases any_ : ps.any fun r => r.name == q.name && run r.type with
  | true =>
    obtain ⟨r, hr, h⟩ := List.any_eq_true.mp any_
    obtain ⟨name, h⟩ := Bool.and_eq_true_iff.mp h
    have once := named_once nd hr hq (eq_of_beq name)
    rw [once] at h
    exact h.symm
  | false =>
    have no : ¬ (q.name == q.name && run q.type) = true := List.any_eq_false.mp any_ q hq
    rw [beq_self_eq_true, Bool.true_and, Bool.not_eq_true] at no
    exact no.symm

/-- No type of a reference carries an invariant of its own. -/
private theorem reference_carries (b : Built) (o : Outer) (prm : RowParams) (k : RefKind) :
    (chapterInput b o prm).chapterSetting.carries (MT.ref k) = [] := by
  rw [carries b o prm (.ref k)]
  rfl

/-! ## The premise -/

section Boundary

variable {g : Given} {p : SourceProgram} {o : Outer} {prm : RowParams} {t : Tree} {c : Callable}
  {bd : Boundary Ty RelClause} {s : EntrySig (chapterInput (builtOf g p) o prm).chapterSetting}

/-- The state takes the length of each parameter of a range-reference kind as
captured. -/
theorem run_captures (source : unreadSource g p = []) (mem : t ∈ (builtOf g p).source.decls) (fn : t.prod = "fn_decl")
    (found : (builtOf g p).callable? (readFn t).name = some c) (boundary : (builtOf g p).boundary? c = some bd)
    (sig : signatureOf (builtOf g p) o (chapterInput (builtOf g p) o prm).chapterSetting some c = some s)
    (formed : s.formed = true) {q : BoundaryParam Ty} (hq : q ∈ bd.params) (mode : q.mode = .rangeRef) :
    s.captures q.name = true ∧ (runNames c).contains q.name = true := by
  obtain ⟨names_, runs⟩ := formed_parts formed
  have params := (signatureParams sig).2
  have written := (names (g := g) (p := p) t mem fn c found).1
  have same := signatureNames sig
  obtain ⟨k, atQ⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨u, atC, passed⟩ := ((boundaryParams boundary).2 k).1 q atQ
  have inC := List.mem_of_getElem? atC
  have marked := Ranges.boundaryRanges source mem fn (by rw [← written, ← same]; exact names_) found boundary q hq
  cases passed with
  | owned | one => cases mode
  | run x paged e =>
    have marked : true = (writtenRanges t).any (·.1 == x) := marked
    obtain ⟨r, hr, name⟩ := List.any_eq_true.mp marked.symm
    have inS : (x, MT.ref (.run paged e), true) ∈ s.params := by
      rw [params]
      exact List.mem_map.mpr ⟨_, inC, rfl⟩
    have ranged : r ∈ s.ranges := by
      obtain ⟨c', hc, _, tree, _⟩ := callable mem fn
      cases Option.some.inj (hc.symm.trans found)
      rw [(signatureClauses sig).2, tree]
      exact hr
    obtain ⟨y, hy, called, element⟩ := runs r ranged
    have once := named_once (key := Prod.fst) names_ hy inS (called.trans (eq_of_beq name))
    rw [once] at element
    have element : ((chapterInput (builtOf g p) o prm).chapterSetting.element (MT.owned (.run paged e))).isSome = true :=
      element
    have entries : ((chapterInput (builtOf g p) o prm).chapterSetting.entryElement (MT.owned (.run paged e))).isNone =
        true := by
      cases paged <;> rfl
    refine ⟨List.any_eq_true.mpr ⟨_, inS, ?_⟩, List.contains_iff_mem.mpr (List.mem_map.mpr
      ⟨_, List.mem_filter.mpr ⟨inC, rfl⟩, rfl⟩)⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true x, rfl⟩, ?_⟩
    change StateSetting.capturesLength (chapterInput (builtOf g p) o prm).chapterSetting (MT.owned (.run paged e)) = true
    unfold StateSetting.capturesLength
    rw [entries, element]
    rfl

/-- `BoundaryRead.captured` of `StateCallsAgree.lean`: a state takes the length of no
other parameter as captured. `plain` is TYPE-8's and FN-2's of the types. -/
theorem captured_run (boundary : (builtOf g p).boundary? c = some bd)
    (sig : signatureOf (builtOf g p) o (chapterInput (builtOf g p) o prm).chapterSetting some c = some s)
    (distinct : (c.params.map Prod.fst).Nodup) {q : BoundaryParam Ty} (hq : q ∈ bd.params)
    (plain : q.mode = .ref → Ranges.Referent q.type) (captures : s.captures q.name = true) : q.mode = .rangeRef := by
  obtain ⟨y, hy, h⟩ := List.any_eq_true.mp captures
  rw [(signatureParams sig).2] at hy
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
  obtain ⟨called, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨name, isRef⟩ := Bool.and_eq_true_iff.mp called
  obtain ⟨k, atQ⟩ := List.mem_iff_getElem?.mp hq
  obtain ⟨u, atC, passed⟩ := ((boundaryParams boundary).2 k).1 q atQ
  obtain rfl := named_once (key := Prod.fst) distinct hw (List.mem_of_getElem? atC) (eq_of_beq name)
  cases passed with
  | owned => cases isRef
  | run => rfl
  | one x t =>
    have plain : Ranges.Referent t := plain rfl
    have h : StateSetting.capturesLength (chapterInput (builtOf g p) o prm).chapterSetting (MT.owned t) = true := h
    unfold StateSetting.capturesLength at h
    have run := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    cases t with
    | run => exact False.elim plain
    | _ => exact absurd run Bool.false_ne_true

/-- `BoundaryRead.contract` of `StateCallsAgree.lean`. `formed` is acceptance's of the
signature, and `refs` the state reading's of the marks `&` [REF-1]. -/
theorem boundaryContract (ok : unreadData g p = []) (mem : t ∈ (builtOf g p).source.decls) (fn : t.prod = "fn_decl")
    (found : (builtOf g p).callable? (readFn t).name = some c) (boundary : (builtOf g p).boundary? c = some bd)
    (sig : signatureOf (builtOf g p) o (chapterInput (builtOf g p) o prm).chapterSetting some c = some s)
    (formed : s.formed = true) (refs : ∀ q ∈ s.params, q.2.2 = (readFn t).refParams.contains q.1) :
    letI := (builtOf g p).typeSys
    ((readFn t).refParams.all fun x =>
      contractsCompared ((writtenSig t s).contractPaths x) (bd.contractPaths x)) = true := by
  letI := (builtOf g p).typeSys
  have source : unreadSource g p = [] := by
    have none_ := ok
    simp only [unreadData, List.append_eq_nil_iff] at none_
    exact none_.1
  have clean : c.unread = [] := by
    have all : (builtOf g p).unreadCallables = [] := by
      have none_ := ok
      simp only [unreadData, Built.unread, List.append_eq_nil_iff] at none_
      exact none_.2.1.1.1.1.1.1
    exact (List.append_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp all c (callable_mem found).1)).1
  have body : c.bodied = true := by
    obtain ⟨c', hc, _, _, body, _⟩ := callable mem fn
    cases Option.some.inj (hc.symm.trans found)
    exact body
  obtain ⟨k, hk, supplied, requires, ensures⟩ := boundaryClauses boundary
  have read := (signatureClauses sig).1
  obtain rfl : k = s.contract := by
    have one := contract_setting (builtOf g p).parts c (settings (builtOf g p) o prm)
      (f := (some : MT → Option (builtOf g p).contractSetting.Ty))
      (g := (some : MT → Option (chapterInput (builtOf g p) o prm).chapterSetting.toRelSetting.Ty)) HEq.rfl
    exact Option.some.inj (hk.symm.trans (one.trans read))
  have params := (signatureParams sig).2
  have distinct : (c.params.map Prod.fst).Nodup := by
    rw [← signatureNames sig]
    exact (formed_parts formed).1
  refine List.all_eq_true.mpr fun x hx => ?_
  have held : ∀ h : (bd.params.any fun q => q.name == x && q.capturesLength) = true,
      s.captures x = true ∧ (runNames c).contains x = true ∧
        (bd.params.any fun q => q.name == x && TypeSys.rangeReferent q.type) = true := by
    intro h
    obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
    obtain ⟨name, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨mode, over_⟩ := Bool.and_eq_true_iff.mp h
    have name : q.name = x := eq_of_beq name
    subst name
    obtain ⟨captures, among⟩ := run_captures source mem fn found boundary sig formed hq (eq_of_beq mode)
    exact ⟨captures, among, List.any_eq_true.mpr ⟨q, hq, Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, over_⟩⟩⟩
  refine contract_compared (sig := writtenSig t s) (consts := (builtOf g p).constantNames)
    (run := bd.params.any fun q => q.name == x && TypeSys.rangeReferent q.type)
    (fun h => ⟨(held h).1, (held h).2.2⟩) ?_ ?_ (fun y hy => constant_known hy) ?_ ?_
  · intro stated hs
    have listed : requireClause (builtOf g p) c stated ∈ bd.requires := by
      rw [requires]
      exact List.mem_map_of_mem hs
    exact ⟨_, listed, rfl, rfl, rfl, fun h => (held h).2.1⟩
  · intro e he
    have listed : ensureClause (builtOf g p) c s.contract.result e ∈ bd.ensures := by
      rw [ensures]
      exact List.mem_map_of_mem he
    refine ⟨_, listed, rfl, rfl, rfl, fun h => (held h).2.1, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨⟨z, ty⟩, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨inside, owned⟩ := List.mem_filter.mp hz
      refine .inl (List.mem_map.mpr ⟨(z, ty, ty.isRef), List.mem_filter.mpr ⟨?_, owned⟩, rfl⟩)
      change _ ∈ s.params
      rw [params]
      exact List.mem_map.mpr ⟨_, inside, rfl⟩
    · exact .inr (constant_known hy)
  · change s.contract.result ∉ _
    rw [contract_result read]
    exact result_apart mem fn found
  · intro carried kind hp
    obtain ⟨q, hq, name, mode, inside, place⟩ := carried_parameter sig boundary
      (reference_carries (builtOf g p) o prm) (written := (writtenEffects t "writes").map (·.1))
      (fun y hy called => (refs y hy).trans (by rw [called]; exact List.contains_iff_mem.mpr hx)) hp
    subst name
    rw [carries (builtOf g p) o prm (.owned q.type)] at inside
    refine ⟨MT, carried, rfl, fun r hr => ?_⟩
    rw [run_named (by rw [boundaryNames boundary]; exact distinct) TypeSys.rangeReferent hq] at hr
    refine asked_read hq mode inside ?_ hr
    rcases place with rfl | ⟨rfl, writes⟩
    · exact .inl rfl
    · exact .inr ⟨by rw [supplied, body]; rfl,
        row_written (Rows.boundaryRow mem fn found clean boundary .writes) writes⟩

/-- The same of a program named `b`. -/
private theorem contractOf {b : Built} (same : b = builtOf g p) (ok : unreadData g p = [])
    {s : EntrySig (chapterInput b o prm).chapterSetting} (mem : t ∈ b.source.decls) (fn : t.prod = "fn_decl")
    (found : b.callable? (readFn t).name = some c) (boundary : b.boundary? c = some bd)
    (sig : signatureOf b o (chapterInput b o prm).chapterSetting some c = some s)
    (formed : s.formed = true) (refs : ∀ q ∈ s.params, q.2.2 = (readFn t).refParams.contains q.1) :
    letI := b.typeSys
    ((readFn t).refParams.all fun x =>
      contractsCompared ((writtenSig t s).contractPaths x) (bd.contractPaths x)) = true := by
  subst same
  exact boundaryContract ok mem fn found boundary sig formed refs

/-- The two clauses of `BoundaryRead` on captured lengths, of a program named `b`. -/
private theorem lengthsOf {b : Built} (same : b = builtOf g p) (source : unreadSource g p = [])
    {s : EntrySig (chapterInput b o prm).chapterSetting} (mem : t ∈ b.source.decls) (fn : t.prod = "fn_decl")
    (found : b.callable? (readFn t).name = some c) (boundary : b.boundary? c = some bd)
    (sig : signatureOf b o (chapterInput b o prm).chapterSetting some c = some s) (distinct : (readFn t).params.Nodup)
    (plain : ∀ q ∈ bd.params, q.mode = .ref → Ranges.Referent q.type) :
    letI := b.typeSys
    (∀ q ∈ bd.params, q.capturesLength = writtenCapturedLength t q.name) ∧
      ∀ q ∈ bd.params, s.captures q.name = true → q.mode = .rangeRef := by
  subst same
  exact ⟨Ranges.boundaryCaptures source mem fn distinct found boundary plain, fun q hq =>
    captured_run boundary sig (by rw [(names (g := g) (p := p) t mem fn c found).1]; exact distinct) hq (plain q hq)⟩

end Boundary

/-- `BoundaryRead.contract` of a function of the source. -/
theorem parallelBoundaryContract {g : Given} {p : SourceProgram} {r : Parallel} (read : readParallel g p = .ok r)
    (clear : r.unread = []) {t : Tree} (mem : t ∈ r.built.source.decls) (fn : t.prod = "fn_decl")
    {sig : EntrySig r.input.chapterSetting} (entry : r.params.entry (readFn t) = some sig) (formed : sig.formed = true)
    (refs : ∀ q ∈ sig.params, q.2.2 = (readFn t).refParams.contains q.1) {bd : Boundary Ty RelClause}
    (selected : boundaryOf r.calls.functions (readFn t).name = some bd) :
    letI := r.built.typeSys
    ((readFn t).refParams.all fun x =>
      contractsCompared ((writtenSig t sig).contractPaths x) (bd.contractPaths x)) = true := by
  obtain ⟨same, _, _, _, ok⟩ := parallelOrigin read
  have hf : readFn t ∈ r.built.source.fns := by
    rw [same] at mem ⊢
    change readFn t ∈ (assemble ((builtOf g p).units.filterMap (·.2))).fns
    rw [assemble_fns]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr fn⟩, rfl⟩
  obtain ⟨c, bd', hc, hb, at_, _⟩ := parallelBoundary read hf
  cases Option.some.inj (at_.symm.trans selected)
  have signed : signatureOf r.built r.outer r.input.chapterSetting some c = some sig := by
    rw [stateEntry, hc] at entry
    exact entry
  exact contractOf (o := r.outer) (prm := r.code.base.params) same (ok clear) mem fn hc hb signed formed refs

/-- `CallReading.boundary` of `StateCallsAgree.lean`, at a function of the source. `formed`
is acceptance's of the signature and `refs` the state reading's of the marks `&`. `plain`
is TYPE-8's and FN-2's of the parameters' types at the instance, and `counts` is EFF-1's:
a page count is read and never written. -/
theorem parallelBoundaryRead {g : Given} {p : SourceProgram} {r : Parallel} (read : readParallel g p = .ok r)
    (clear : r.unread = []) {t : Tree} (mem : t ∈ r.built.source.decls) (fn : t.prod = "fn_decl")
    {sig : EntrySig r.input.chapterSetting} (entry : r.params.entry (readFn t) = some sig) (formed : sig.formed = true)
    (refs : ∀ q ∈ sig.params, q.2.2 = (readFn t).refParams.contains q.1) {bd : Boundary Ty RelClause}
    (selected : boundaryOf r.calls.functions (readFn t).name = some bd)
    (plain : ∀ q ∈ bd.params, q.mode = .ref → Ranges.Referent q.type)
    (counts : ∀ e ∈ bd.row, e.pageCount = true → e.cat = .reads) :
    letI := r.built.typeSys
    BoundaryRead t sig (MT.owned : Ty → r.input.chapterSetting.Ty) bd := by
  letI := r.built.typeSys
  obtain ⟨same, _, _, _, ok⟩ := parallelOrigin read
  have hf : readFn t ∈ r.built.source.fns := by
    have mem := mem
    rw [same] at mem ⊢
    change readFn t ∈ (assemble ((builtOf g p).units.filterMap (·.2))).fns
    rw [assemble_fns]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr fn⟩, rfl⟩
  obtain ⟨c, bd', hc, hb, at_, _⟩ := parallelBoundary read hf
  cases Option.some.inj (at_.symm.trans selected)
  have signed : signatureOf r.built r.outer r.input.chapterSetting some c = some sig := by
    have entry := entry
    rw [stateEntry, hc] at entry
    exact entry
  have written : c.params.map Prod.fst = (readFn t).params := by
    have mem := mem
    rw [same] at mem hc
    exact (names (g := g) (p := p) t mem fn c hc).1
  have distinct : (readFn t).params.Nodup := by
    rw [← written, ← signatureNames signed]
    exact (formed_parts formed).1
  have source : unreadSource g p = [] := by
    have none_ := ok clear
    simp only [unreadData, List.append_eq_nil_iff] at none_
    exact none_.1
  obtain ⟨params, refs_, types⟩ := parallelParams read mem fn distinct entry refs selected
  have ranges := Ranges.parallelRanges read clear mem fn distinct selected plain
  obtain ⟨captures, captured⟩ := lengthsOf (o := r.outer) (prm := r.code.base.params) same source mem fn hc hb signed
    distinct plain
  obtain ⟨reads, writes⟩ := Rows.parallelRow read clear mem fn selected
  exact
    { params, modes := fun q hq => ⟨refs_ q hq, ranges q hq⟩, captures, captured, types, reads, writes
      regions := parallelRegions read clear hf selected counts
      contract := parallelBoundaryContract read clear mem fn entry formed refs selected }

end Kernel.ReadProgram.Declarations.Contracts
