module

public import Whitefoot.ReadRecords.BodiesProof
public import Whitefoot.ReadRecords.Items

/-!
# Every item a derivation gives meets the source format (GRAM-2)

`readItem_format` is what the source format asks of an item reader, with no
hypothesis but the item's derivation, and `unread_reported` says that the
reader leaves no form out in silence: what it reports is the entry former, and every other form has its
arm.
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView WTok TyW CVTok Param Generic FnSigW FieldView MemberView BindEntry DeclView AliasView
  ItemView CallW)
open L3.SourceRecord (token covered roleCovered tokensCovered typePath pathShape truthRow callablePath typeTokens items
  signature signaturePaths effectRow genericParam genericHeader constName ItemSyntax ItemFormat)

/-! ## The conditions of the source format, part by part -/

/-- A name of `clientNames` is one word or a use. -/
def ClientCovered (f : FileId) (r : RecordView) (x : Modules.Use × Option (Option String × String)) : Prop :=
  (match x.1.kind with
    | .path dom q => covered f r dom q
    | _ => true) = true

/-- Every path a declaration writes is one name or a use. -/
structure DeclCovers (f : FileId) (r : RecordView) (d : DeclView) : Prop where
  params : ∀ x ∈ d.header.params ++ d.header.results, TypeCovered f r x
  generics : ∀ g ∈ d.header.generics, GenericCovers f r g
  fields : ∀ x ∈ d.fields, tokensCovered f r x.ty = true
  const : tokensCovered f r d.constTy = true
  value : ∀ q xs v fs, CVTok.construct q xs v fs ∈ d.cvalue → tokensCovered f r (.name q xs.length :: xs.flatten) = true
  members : ∀ m ∈ d.members, (∀ x ∈ m.sig.params ++ m.sig.results, TypeCovered f r x) ∧
    signaturePaths f r m.sig.row m.sig.clauses = true
  binds : ∀ q xs, d.bindsTo = some (q, xs) → covered f r .typeName q = true ∧ ∀ x ∈ xs, tokensCovered f r x = true
  entries : ∀ e ∈ d.entries, roleCovered f r (fnArgNameUse e.fn none default) = true ∧
    ∀ x ∈ e.qualifier ++ e.targs, tokensCovered f r x = true
  row : signaturePaths f r d.header.row d.header.clauses = true
  clients : ∀ x ∈ d.clientNames, ClientCovered f r x
  stmts : ∀ s ∈ d.stmts, StmtOk s ∧ StmtCovers f r s

theorem written_call {d : DeclView} {i : Nat} {c : CallW} (h : (i, c) ∈ d.writtenCalls) :
    ∃ s ∈ d.stmts, c ∈ s.calls := by
  unfold DeclView.writtenCalls at h
  obtain ⟨⟨j, s⟩, hs, h⟩ := List.mem_flatMap.mp h
  obtain ⟨c', hc, e⟩ := List.mem_map.mp h
  cases e
  exact ⟨s, indexed_mem hs, hc⟩

theorem paths_of {f : FileId} {r : RecordView} {d : DeclView} (h : DeclCovers f r d) :
    L3.SourceRecord.paths f r d = true := by
  have call : ∀ i c, (i, c) ∈ d.writtenCalls → CallCovers f r c := by
    intro i c hc
    obtain ⟨s, hs, hc⟩ := written_call hc
    exact (h.stmts s hs).2.exprs _ (calls_exprs hc) c rfl
  have raw : ∀ x ∈ L3.rawItems d, tokensCovered f r x.2.1 = true := by
    intro x hx
    unfold L3.rawItems at hx
    rcases List.mem_append.mp hx with hx | hx
    · unfold L3.nonInitializerItems at hx
      dsimp only at hx
      simp only [List.mem_append] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · unfold DeclView.writtenTypes at hx
        simp only [List.mem_append] at hx
        rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact h.params p hp
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
          obtain ⟨hg, e⟩ := List.mem_filter.mp hg
          exact (h.generics g hg).const (by simpa using e)
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
          exact h.fields g hg
        · split at hx
          · cases hx
          · rw [List.mem_singleton.mp hx]
            exact h.const
        · obtain ⟨⟨i, s⟩, hs, hx⟩ := List.mem_flatMap.mp hx
          have hs := h.stmts s (indexed_mem hs)
          dsimp only at hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hx
            have lit := hs.1.literals a ha
            split at e
            · split at e
              · cases e
              · cases e
                exact literal_covers lit
            · cases e
          · split at hx
            · rename_i q bare bs rest src moved e
              have form := hs.1.form
              unfold FormOk at form
              rw [e] at form
              rw [form.2] at hx
              cases hx
            · cases hx
        · obtain ⟨⟨i, c⟩, hc, hx⟩ := List.mem_flatMap.mp hx
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          exact (call i c hc).types t ht
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        unfold L3.formalTypes at ht
        obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hs
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact (h.generics g hg).types s e p hp
      · obtain ⟨m, hm, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact (h.members m hm).1 p hp
      · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        exact (h.entries e he).2 t ht
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        cases hb : d.bindsTo with
        | none => rw [hb] at ht; cases ht
        | some x =>
          obtain ⟨q, xs⟩ := x
          rw [hb] at ht
          exact (h.binds q xs hb).2 t ht
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      unfold DeclView.initializerCalls at hc
      dsimp only at hc
      obtain ⟨⟨i, q, xs, v⟩, at', rfl⟩ := List.mem_map.mp hc
      obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp (indexed_mem at')
      split at e
      · cases e
        exact h.value _ _ _ _ ht
      · cases e
  unfold L3.SourceRecord.paths
  dsimp only
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨raw, ?_⟩, ?_⟩, ?_⟩, ?_⟩, h.row⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hb : d.bindsTo with
    | none => rfl
    | some x =>
      obtain ⟨q, xs⟩ := x
      rw [Option.all_some, role_group]
      exact (h.binds q xs hb).1
  · exact fun e he => (h.entries e he).1
  · exact fun g hg => ⟨(h.generics g hg).group, (h.generics g hg).paths⟩
  · exact fun m hm => (h.members m hm).2
  · exact h.clients
  · rintro ⟨i, c⟩ hc
    have cov := (call i c hc).callee
    dsimp only
    split
    · rename_i e
      rwa [ite_eq_left e] at cov
    · rename_i e
      rwa [ite_eq_right e] at cov
  · intro s hs
    have ok := h.stmts s hs
    split
    · rename_i q bare bs rest src moved e
      rw [role_group]
      exact ok.2.form _ _ _ _ _ _ e
    · rename_i e arms hk
      have form := ok.1.form
      unfold FormOk at form
      rw [hk] at form
      rw [List.all_eq_true]
      intro a ha
      have head := form a ha
      split
      · rename_i t suffix hh
        rw [hh] at head
        exact literal_covers head
      · rfl
    · rfl

/-- The shape of a declaration, part by part. -/
structure DeclShape (d : DeclView) : Prop where
  generics : genericHeader d = true
  signature : signature d.header.params d.header.results = true
  members : ∀ m ∈ d.members, L3.SourceRecord.signature m.sig.params m.sig.results = true
  fields : ∀ x ∈ d.fields, typeTokens x.ty = true
  const : (if d.kind == .constDecl then constName d.name && typeTokens d.constTy && L3.SourceRecord.values 1 d.cvalue
    else d.constTy.isEmpty && d.cvalue.isEmpty) = true
  binding : (d.bindsTo.isSome == (d.kind == .binding)) = true
  binds : ∀ q xs, d.bindsTo = some (q, xs) → typePath q = true ∧ items xs = true
  entries : ∀ e ∈ d.entries, token [.ident] e.member = true ∧ callablePath e.fn e.qualifier.length = true ∧
    items (e.qualifier ++ e.targs) = true
  stmts : ∀ s ∈ d.stmts, StmtOk s

theorem shape_of {d : DeclView} (h : DeclShape d) : L3.SourceRecord.shape d = true := by
  unfold L3.SourceRecord.shape
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.generics, h.signature⟩, h.members⟩, h.fields⟩, h.const⟩, h.binding⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hb : d.bindsTo with
    | none => rfl
    | some x =>
      obtain ⟨q, xs⟩ := x
      rw [Option.all_some, (h.binds q xs hb).1, (h.binds q xs hb).2]
      rfl
  · exact fun e he => ⟨⟨(h.entries e he).1, (h.entries e he).2.1⟩, (h.entries e he).2.2⟩
  · rintro ⟨i, c⟩ hc
    obtain ⟨s, hs, hc⟩ := written_call hc
    have ok := ((h.stmts s hs).exprs _ (calls_exprs hc)).call c rfl
    have callee := ok.callee
    simp only [Bool.and_eq_true] at callee
    exact ⟨⟨⟨callee, ok.member⟩, ok.bare⟩, ok.targs⟩
  · intro s hs
    have ok := h.stmts s hs
    refine ⟨fun a ha => ?_, ?_⟩
    · have lit := ok.literals a ha
      split
      · exact lit
      · rfl
    · have form := ok.form
      unfold FormOk at form
      split
      · rename_i q bare bs rest src moved e
        rw [e] at form
        rw [form.1, form.2]
        rfl
      · rename_i e arms hk
        rw [hk] at form
        rw [List.all_eq_true]
        intro a ha
        have head := form a ha
        split
        · rename_i t suffix hh
          rw [hh] at head
          exact head
        · rfl
      · rfl

/-- What a declaration's reader gives. -/
structure DeclOk (f : FileId) (res : Got DeclView) : Prop where
  fine : Fine f res.2
  shape : DeclShape res.1
  kinds : L3.SourceRecord.kindShape res.1 = true
  covers : ∀ r, Within r res.2 → DeclCovers f r res.1
  untyped : res.1.typing = []

/-! ## Fields -/

def FieldOk (variant : Option String) (x : FieldView × List (Modules.Use × Option (Option String × String))) : Prop :=
  typeTokens x.1.ty = true ∧ token [.ident] x.1.name = true ∧ x.1.variant = variant

def FieldCovers (f : FileId) (r : RecordView) (x : FieldView × List (Modules.Use × Option (Option String × String))) : Prop :=
  tokensCovered f r x.1.ty = true ∧ ∀ u ∈ x.2, ClientCovered f r u

theorem readField_ok {w : Where} {own : Binders} {variant : Option String} {n : Tree} (h : Good n)
    (hq : n.prod = "field" ∨ n.prod = "vfield") :
    ∃ v, (readField w own variant n).1 = some v ∧ Fine w.file (readField w own variant n).2 ∧ FieldOk variant v ∧
      ∀ r, Within r (readField w own variant n).2 → FieldCovers w.file r v := by
  obtain ⟨x, hx⟩ : ∃ x, leaf? n .ident = some x := by
    rcases hq with hq | hq <;> exact h.hasLeaf hq .ident (by decide +kernel)
  obtain ⟨t, ht⟩ : ∃ t, child? n "type" = some t := by
    rcases hq with hq | hq <;> exact h.has hq "type" (by decide +kernel)
  have type := typeOf_ok (w := w) h (.inl rfl) ht
  unfold readField
  rw [hx]
  dsimp only
  refine ⟨_, rfl, type.fine.append (fine_roots _ _), ⟨type.complete, token_of (h.word hx) (by simp), rfl⟩, fun r hr => ?_⟩
  have hr := (within_append.mp hr).1
  exact ⟨type.covers r hr, fun u hu => client_covers type.fine hr hu⟩

theorem typeInvariants_ok {w : Where} {n : Tree} (h : Good n) : Fine w.file (typeInvariants w n) := by
  unfold typeInvariants
  refine fine_join fun m hm => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  exact readProof_ok (h.childIn hk).good

theorem header_all {d : DeclView} (k : d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum ∨ d.kind = .interface)
    (h : d.header.generics.all genericParam = true) : genericHeader d = true := by
  unfold genericHeader
  rcases k with k | k | k | k <;> rw [k] <;> exact h

theorem no_calls {P : Modules.StmtW → Prop} : ∀ s ∈ ([] : List Modules.StmtW), P s := fun _ h => by cases h

/-! ## Structs and enums -/

theorem readStruct_ok {w : Where} {n : Tree} {x : Tok} (h : Good n) (hx : Word x .typeid) :
    DeclOk w.file (readStruct w n x) := by
  obtain ⟨gf, gp, gc⟩ := readGenerics_ok (w := w) h
  unfold readStruct
  dsimp only
  generalize readGenerics w (child? n "generics") = gs at gf gp gc ⊢
  have fs := gather_all (f := w.file) (read := readField w (headerBinders gs.1) none) (ns := children n "field")
    (P := FieldOk none) (C := FieldCovers w.file) fun k hk => readField_ok (h.childIn hk).good (.inl (h.childIn hk).prod)
  generalize gather (readField w (headerBinders gs.1) none) (children n "field") = fs' at fs ⊢
  refine ⟨(gf.append fs.1).append (typeInvariants_ok h), ?_, ?_, fun r hr => ?_, rfl⟩
  · refine ⟨header_all (.inr (.inl rfl)) gp, rfl, fun _ hm => (by cases hm), fun y hy => ?_, rfl, rfl,
      fun _ _ e => (by cases e), fun _ he => (by cases he), no_calls⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact (fs.2.1 v hv).1
  · have all : (fs'.1.map (·.1)).all (fun f => token [.ident] f.name && f.variant.isNone) = true := by
      rw [List.all_eq_true]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      rw [(fs.2.1 v hv).2.1, (fs.2.1 v hv).2.2]
      rfl
    unfold L3.SourceRecord.kindShape L3.SourceRecord.nameClass L3.SourceRecord.formParts
    dsimp only
    rw [hx.typeId, all]
    rfl
  · obtain ⟨hr, _⟩ := within_append.mp hr
    obtain ⟨hg, hf⟩ := within_append.mp hr
    refine ⟨fun _ hm => (by cases hm), gc r hg, fun y hy => ?_, rfl, fun _ _ _ _ m => (by cases m),
      fun _ hm => (by cases hm), fun _ _ e => (by cases e), fun _ he => (by cases he), rfl, fun u hu => ?_, no_calls⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      exact (fs.2.2 r hf v hv).1
    · obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
      exact (fs.2.2 r hf v hv).2 u hu

abbrev VariantRead := String × List (FieldView × List (Modules.Use × Option (Option String × String)))

theorem readVariant_ok {w : Where} {own : Binders} {n : Tree} (h : Good n) (hq : n.prod = "variant") :
    ∃ v, (readVariant w own n).1 = some v ∧ Fine w.file (readVariant w own n).2 ∧
      (token [.typeid] v.1 = true ∧ ∀ x ∈ v.2, FieldOk (some v.1) x) ∧
      ∀ r, Within r (readVariant w own n).2 → ∀ x ∈ v.2, FieldCovers w.file r x := by
  obtain ⟨x, hx⟩ := h.hasLeaf hq .typeid (by decide +kernel)
  have fs := gather_all (f := w.file) (read := readField w own (some x.text))
    (ns := ((child? n "vfield_list").map (children · "vfield")).getD [])
    (P := FieldOk (some x.text)) (C := FieldCovers w.file) fun k hk =>
      readField_ok (listed h hk).1 (.inr (listed h hk).2.1)
  unfold readVariant
  rw [hx]
  exact ⟨_, rfl, fs.1, ⟨token_of (h.word hx) (by simp), fs.2.1⟩, fs.2.2⟩

theorem readEnum_ok {w : Where} {n : Tree} {x : Tok} (h : Good n) (hx : Word x .typeid) :
    DeclOk w.file (readEnum w n x) := by
  obtain ⟨gf, gp, gc⟩ := readGenerics_ok (w := w) h
  unfold readEnum
  dsimp only
  generalize readGenerics w (child? n "generics") = gs at gf gp gc ⊢
  have vs := gather_all (f := w.file) (read := readVariant w (headerBinders gs.1)) (ns := children n "variant")
    (P := fun v : VariantRead => token [.typeid] v.1 = true ∧ ∀ x ∈ v.2, FieldOk (some v.1) x)
    (C := fun r (v : VariantRead) => ∀ x ∈ v.2, FieldCovers w.file r x) fun k hk =>
      readVariant_ok (h.childIn hk).good (h.childIn hk).prod
  generalize gather (readVariant w (headerBinders gs.1)) (children n "variant") = vs' at vs ⊢
  have field : ∀ y ∈ (vs'.1.flatMap (·.2)).map (·.1), ∃ v ∈ vs'.1, ∃ z ∈ v.2, z.1 = y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨v, hv, hz⟩ := List.mem_flatMap.mp hz
    exact ⟨v, hv, z, hz, rfl⟩
  refine ⟨gf.append vs.1, ?_, ?_, fun r hr => ?_, rfl⟩
  · refine ⟨header_all (.inr (.inr (.inl rfl))) gp, rfl, fun _ hm => (by cases hm), fun y hy => ?_, rfl, rfl,
      fun _ _ e => (by cases e), fun _ he => (by cases he), no_calls⟩
    obtain ⟨v, hv, z, hz, rfl⟩ := field y hy
    exact ((vs.2.1 v hv).2 z hz).1
  · have names : (vs'.1.map (·.1)).all (token [.typeid]) = true := by
      rw [List.all_eq_true]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      exact (vs.2.1 v hv).1
    have all : ((vs'.1.flatMap (·.2)).map (·.1)).all
        (fun f => token [.ident] f.name && f.variant.any (vs'.1.map (·.1)).contains) = true := by
      rw [List.all_eq_true]
      intro y hy
      obtain ⟨v, hv, z, hz, rfl⟩ := field y hy
      obtain ⟨_, a, b⟩ := (vs.2.1 v hv).2 z hz
      rw [a, b]
      simp only [Option.any_some, Bool.true_and, List.contains_iff_mem]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
    unfold L3.SourceRecord.kindShape L3.SourceRecord.nameClass L3.SourceRecord.formParts
    dsimp only
    rw [hx.typeId, all, names]
    rfl
  · obtain ⟨hg, hf⟩ := within_append.mp hr
    refine ⟨fun _ hm => (by cases hm), gc r hg, fun y hy => ?_, rfl, fun _ _ _ _ m => (by cases m),
      fun _ hm => (by cases hm), fun _ _ e => (by cases e), fun _ he => (by cases he), rfl, fun u hu => ?_, no_calls⟩
    · obtain ⟨v, hv, z, hz, rfl⟩ := field y hy
      exact (vs.2.2 r hf v hv z hz).1
    · obtain ⟨z, hz, hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨v, hv, hz⟩ := List.mem_flatMap.mp hz
      exact (vs.2.2 r hf v hv z hz).2 u hu

/-! ## Functions and interfaces -/

/-- A function with no reports supplies the same guarantee for each
return statement, including statements nested in control flow. -/
theorem readFn_statement {w : Where} {n : Tree} {x : Tok} {s : Modules.StmtW}
    (good : Good n) (mem : s ∈ (readFn w n x).1.stmts) :
    StmtReading s ((readFn w n x).2.unread = []) := by
  have body := readBody_ok (w := { w with role := .body }) good
  unfold readFn at mem ⊢
  dsimp only at mem ⊢
  split at mem
  · exact (body.statements s mem).enclosing fun clean => (List.append_eq_nil_iff.mp clean).2
  · cases mem

theorem readFn_ok {w : Where} {n : Tree} {x : Tok} (h : Good n) (hq : n.prod = "fn_decl") (hx : Word x .ident) :
    DeclOk w.file (readFn w n x) := by
  obtain ⟨gf, gp, gc⟩ := readGenerics_ok (w := { w with role := .signature }) h
  unfold readFn
  dsimp only
  generalize readGenerics { w with role := .signature } (child? n "generics") = gs at gf gp gc ⊢
  have sig := readSignature_ok (cls := .header) (w := { w with role := .signature }) (outer := headerBinders gs.1) h (.inl hq)
  generalize readSignature .header { w with role := .signature } (headerBinders gs.1) n = sg at sig ⊢
  have body := readBody_ok (w := { w with role := .body }) h
  generalize readBody { w with role := .body } n = bd at body ⊢
  have stmts : ∀ s ∈ (if writes n "{" then bd.1 else []), s ∈ bd.1 := by
    intro s hs
    split at hs
    · exact hs
    · cases hs
  have fine : Fine w.file (gs.2 ++ sg.2) := Fine.append (f := w.file) gf sig.fine
  refine ⟨Fine.append (f := w.file) fine body.fine, ?_, ?_, fun r hr => ?_, rfl⟩
  · exact ⟨header_all (.inl rfl) gp, sig.signature, fun _ hm => (by cases hm), fun _ hm => (by cases hm), rfl, rfl,
      fun _ _ e => (by cases e), fun _ he => (by cases he), fun s hs => body.stmts s (stmts s hs)⟩
  · unfold L3.SourceRecord.kindShape L3.SourceRecord.nameClass L3.SourceRecord.formParts
    dsimp only
    rw [hx.notTypeId, sig.row]
    cases writes n "{" <;> rfl
  · obtain ⟨hr, hb⟩ := within_append.mp hr
    obtain ⟨hg, hs⟩ := within_append.mp hr
    exact ⟨sig.types r hs, gc r hg, fun _ hm => (by cases hm), rfl, fun _ _ _ _ m => (by cases m),
      fun _ hm => (by cases hm), fun _ _ e => (by cases e), fun _ he => (by cases he), sig.paths r hs,
      fun u hu => client_covers fine hr hu,
      fun s hs => ⟨body.stmts s (stmts s hs), body.covers r hb s (stmts s hs)⟩⟩

theorem readMember_ok {w : Where} {own : Binders} {n : Tree} (h : Good n) (hq : n.prod = "fn_sig") :
    ∃ v, (readMember w own n).1 = some v ∧ Fine w.file (readMember w own n).2 ∧
      (token [.ident] v.name = true ∧ signature v.sig.params v.sig.results = true ∧ effectRow v.sig.row = true) ∧
      ∀ r, Within r (readMember w own n).2 → (∀ x ∈ v.sig.params ++ v.sig.results, TypeCovered w.file r x) ∧
        signaturePaths w.file r v.sig.row v.sig.clauses = true := by
  obtain ⟨x, hx⟩ := h.hasLeaf hq .ident (by decide +kernel)
  have sig := readSignature_ok (cls := .member) (w := w) (outer := own) h (.inr hq)
  unfold readMember
  rw [hx]
  exact ⟨_, rfl, sig.fine, ⟨token_of (h.word hx) (by simp), sig.signature, sig.row⟩, fun r hr => ⟨sig.types r hr, sig.paths r hr⟩⟩

theorem readInterface_ok {w : Where} {n : Tree} {x : Tok} (h : Good n) (hx : Word x .typeid) :
    DeclOk w.file (readInterface w n x) := by
  obtain ⟨gf, gp, gc⟩ := readGenerics_ok (w := w) h
  unfold readInterface
  dsimp only
  generalize readGenerics w (child? n "generics") = gs at gf gp gc ⊢
  have ms := gather_all (f := w.file) (read := readMember w (headerBinders gs.1)) (ns := children n "fn_sig")
    (P := fun v => token [.ident] v.name = true ∧ signature v.sig.params v.sig.results = true ∧
      effectRow v.sig.row = true)
    (C := fun r v => (∀ x ∈ v.sig.params ++ v.sig.results, TypeCovered w.file r x) ∧
        signaturePaths w.file r v.sig.row v.sig.clauses = true) fun k hk =>
      readMember_ok (h.childIn hk).good (h.childIn hk).prod
  generalize gather (readMember w (headerBinders gs.1)) (children n "fn_sig") = ms' at ms ⊢
  refine ⟨gf.append ms.1, ?_, ?_, fun r hr => ?_, rfl⟩
  · exact ⟨header_all (.inr (.inr (.inr rfl))) gp, rfl, fun m hm => (ms.2.1 m hm).2.1, fun _ hm => (by cases hm), rfl, rfl,
      fun _ _ e => (by cases e), fun _ he => (by cases he), no_calls⟩
  · have all : ms'.1.all (fun m => token [.ident] m.name && effectRow m.sig.row) = true := by
      rw [List.all_eq_true]
      intro m hm
      rw [(ms.2.1 m hm).1, (ms.2.1 m hm).2.2]
      rfl
    unfold L3.SourceRecord.kindShape L3.SourceRecord.nameClass L3.SourceRecord.formParts
    dsimp only
    rw [hx.typeId, all]
    rfl
  · obtain ⟨hg, hm⟩ := within_append.mp hr
    exact ⟨fun _ hm => (by cases hm), gc r hg, fun _ hm => (by cases hm), rfl, fun _ _ _ _ m => (by cases m),
      ms.2.2 r hm, fun _ _ e => (by cases e), fun _ he => (by cases he), rfl, fun _ hu => (by cases hu), no_calls⟩

/-! ## Bindings -/

theorem items_append {a b : List TyW} (ha : items a = true) (hb : items b = true) : items (a ++ b) = true := by
  unfold L3.SourceRecord.items at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

theorem readEntry_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "fn_bind") :
    ∃ v, (readEntry w n).1 = some v ∧ Fine w.file (readEntry w n).2 ∧
      (token [.ident] v.member = true ∧ callablePath v.fn v.qualifier.length = true ∧
        items (v.qualifier ++ v.targs) = true) ∧
      ∀ r, Within r (readEntry w n).2 → roleCovered w.file r (fnArgNameUse v.fn none default) = true ∧
        ∀ x ∈ v.qualifier ++ v.targs, tokensCovered w.file r x = true := by
  obtain ⟨x, hx⟩ := h.hasLeaf hq .ident (by decide +kernel)
  obtain ⟨k, hk⟩ := h.has hq "callee" (by decide +kernel)
  obtain ⟨c, hc, ok⟩ := readCallee_ok (w := w) h true hk
  have targs := targsOf_ok (w := w) h
  unfold readEntry
  dsimp only
  rw [hx, hc, hk]
  dsimp only
  refine ⟨_, rfl, (ok.fine.append targs.fine).append (fine_roots _ _), ⟨token_of (h.word hx) (by simp), ?_,
    items_append (fills_items ok.bare) (fills_items targs.fills)⟩, fun r hr => ?_⟩
  · exact ok.parts.callable fun e => by rw [ok.plain e]; rfl
  · obtain ⟨hr, _⟩ := within_append.mp hr
    obtain ⟨hc', ht⟩ := within_append.mp hr
    obtain ⟨look, bare⟩ := ok.covers r hc'
    refine ⟨ok.parts.covers look, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact bare y hy
    · exact targs.covers r ht y hy

theorem readBinding_ok {w : Where} {n : Tree} {x : Tok} (h : Good n) (hq : n.prod = "binding_decl")
    (hx : Word x .typeid) : DeclOk w.file (readBinding w n x) := by
  have either : ∃ p ∈ ["pack_use", "type_path"], ∃ k, child? n p = some k := by
    rcases h.oneOf hq [] ["pack_use", "type_path"] (by decide +kernel) with ⟨_, no, _⟩ | e
    · cases no
    · exact e
  obtain ⟨pre, y, nm, front, wy, list⟩ := group_parts h either
  have args := readTargs_ok (w := w) (o := (groupParts n).2) list
  have es := gather_all (f := w.file) (read := readEntry w) (ns := children n "fn_bind")
    (P := fun v => token [.ident] v.member = true ∧ callablePath v.fn v.qualifier.length = true ∧
        items (v.qualifier ++ v.targs) = true)
    (C := fun r v => roleCovered w.file r (fnArgNameUse v.fn none default) = true ∧
        ∀ x ∈ v.qualifier ++ v.targs, tokensCovered w.file r x = true) fun k hk =>
      readEntry_ok (h.childIn hk).good (h.childIn hk).prod
  unfold readBinding
  dsimp only
  generalize groupParts n = gp at nm list args ⊢
  obtain ⟨names, l⟩ := gp
  dsimp only at nm list args ⊢
  subst nm
  generalize readTargs w l = as at args ⊢
  generalize gather (readEntry w) (children n "fn_bind") = es' at es ⊢
  have fu := pathUse_fine w .typeName (pathOf (pre ++ [y])) (site := spanOf w.file (pre ++ [y])) rfl
  refine ⟨((fu.append args.fine).append (fine_roots _ _)).append es.1, ?_, ?_, fun r hr => ?_, rfl⟩
  · refine ⟨rfl, rfl, fun _ hm => (by cases hm), fun _ hm => (by cases hm), rfl, rfl, fun q xs e => ?_, es.2.1, no_calls⟩
    cases e
    exact ⟨front_type front wy, fills_items args.fills⟩
  · unfold L3.SourceRecord.kindShape L3.SourceRecord.nameClass L3.SourceRecord.formParts
    dsimp only
    rw [hx.typeId]
    rfl
  · obtain ⟨hr, he⟩ := within_append.mp hr
    obtain ⟨hr, _⟩ := within_append.mp hr
    obtain ⟨hu, ha⟩ := within_append.mp hr
    refine ⟨fun _ hm => (by cases hm), fun _ hm => (by cases hm), fun _ hm => (by cases hm), rfl,
      fun _ _ _ _ m => (by cases m), fun _ hm => (by cases hm), fun q xs e => ?_, es.2.2 r he, rfl,
      fun _ hu => (by cases hu), no_calls⟩
    cases e
    exact ⟨pathUse_covered (w := w) rfl hu, args.covers r ha⟩

/-! ## Consts and aliases -/

theorem readConst_ok {w : Where} {n : Tree} {x : Tok} (h : Good n) (hq : n.prod = "const_decl") (hx : Word x .ident) :
    DeclOk w.file (readConst w n x) := by
  obtain ⟨t, ht⟩ := h.has hq "type" (by decide +kernel)
  obtain ⟨c, hc⟩ := h.has hq "cvalue" (by decide +kernel)
  have type := typeOf_ok (w := w) h (.inl rfl) ht
  have value := readValue_ok (w := w) (h.child hc).good (h.child hc).prod
  unfold readConst
  dsimp only
  rw [hc]
  dsimp only
  generalize typeOf w n = ty at type ⊢
  generalize readValue w c = v at value ⊢
  have name : constName x.text = true := by
    unfold L3.SourceRecord.constName
    have := L3.ident_colon (token_of hx (roles := [.ident]) (by simp))
    simpa using this
  refine ⟨(type.fine.append (fine_roots _ _)).append value.fine, ?_, ?_, fun r hr => ?_, rfl⟩
  · refine ⟨rfl, rfl, fun _ hm => (by cases hm), fun _ hm => (by cases hm), ?_, rfl, fun _ _ e => (by cases e),
      fun _ he => (by cases he), no_calls⟩
    show (constName x.text && typeTokens (spelledToks ty.1) && L3.SourceRecord.values 1 v.1) = true
    rw [name, type.complete, one_value value.one]
    rfl
  · unfold L3.SourceRecord.kindShape L3.SourceRecord.nameClass L3.SourceRecord.formParts
    dsimp only
    rw [hx.notTypeId]
    rfl
  · obtain ⟨hr, hv⟩ := within_append.mp hr
    obtain ⟨ht', _⟩ := within_append.mp hr
    exact ⟨fun _ hm => (by cases hm), fun _ hm => (by cases hm), fun _ hm => (by cases hm), type.covers r ht',
      value.covers r hv, fun _ hm => (by cases hm), fun _ _ e => (by cases e), fun _ he => (by cases he), rfl,
      fun u hu => client_covers type.fine ht' hu, no_calls⟩

theorem readAlias_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "alias_decl") :
    ∃ a, (readAlias w n).1 = some a ∧ (readAlias w n).2 = {} ∧ L3.SourceRecord.aliasClass a = true := by
  obtain ⟨ks, rfl, s⟩ := h.open hq (e := .seq [k "alias", .alt [.term .ident, .term .typeid], k "=",
    .alt [k "pkg", k "std", .term .ident], .star (.seq [k "::", .alt [.term .ident, .term .typeid]]), k ";"])
    (by decide +kernel)
  have shaped : ∀ t, Tree.leaf t ∈ ks → t.shaped = true := fun t m => h.leaf m
  obtain ⟨a, b1, e1, _, h1⟩ := seq_term s
  obtain ⟨xs, b2, e2, hxs, h2⟩ := inv_seqCons h1
  obtain ⟨e, b3, e3, _, h3⟩ := seq_term h2
  obtain ⟨rs, b4, e4, hrs, h4⟩ := inv_seqCons h3
  obtain ⟨x, ex, wx⟩ : ∃ x, xs = [.leaf x] ∧ (satisfies x .ident = true ∨ satisfies x .typeid = true) := by
    obtain ⟨y, hy, hh⟩ := inv_alt hxs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · obtain ⟨t, rfl, st⟩ := inv_term hh
      exact ⟨t, rfl, .inl st⟩
    · obtain ⟨t, rfl, st⟩ := inv_term hh
      exact ⟨t, rfl, .inr st⟩
  obtain ⟨root, er⟩ : ∃ t, rs = [.leaf t] := by
    obtain ⟨y, hy, hh⟩ := inv_alt hrs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> obtain ⟨t, rfl, _⟩ := inv_term hh <;> exact ⟨t, rfl⟩
  have lv : leaves (.node "alias_decl" ks) = a :: x :: e :: root :: toksOf b4 := by
    rw [leaves_node, e1, e2, ex, e3, e4, er]
    simp
  have sx : x.shaped = true := shaped x (by rw [e1, e2, ex]; simp)
  unfold readAlias
  rw [lv]
  refine ⟨_, rfl, rfl, ?_⟩
  unfold L3.SourceRecord.aliasClass
  dsimp only
  rcases wx with wx | wx
  · rw [ident_typeid wx, Word.notTypeId ⟨sx, wx⟩]
    rfl
  · rw [wx, Word.typeId ⟨sx, wx⟩]
    rfl

/-! ## Items -/

/-- The spans a declaration carries are no part of its form. -/
theorem DeclOk.sites {f : FileId} {res : Got DeclView} (h : DeclOk f res) (m : Met) (b : Bool)
    (sels : List Modules.SelectionW) :
    DeclOk f ({ withSites res.1 m with isPublic := b, selections := sels }, res.2) := by
  refine ⟨h.fine, ⟨h.shape.generics, h.shape.signature, h.shape.members, h.shape.fields, h.shape.const, h.shape.binding,
    h.shape.binds, h.shape.entries, h.shape.stmts⟩, h.kinds, fun r hr => ?_, h.untyped⟩
  have c := h.covers r hr
  exact ⟨c.params, c.generics, c.fields, c.const, c.value, c.members, c.binds, c.entries, c.row, c.clients, c.stmts⟩

def declProductions : List String :=
  ["fn_decl", "struct_decl", "enum_decl", "interface_decl", "binding_decl", "const_decl"]

theorem readDecl_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod ∈ declProductions) :
    ∃ res m, readDecl w n = (some (withSites res.1 m), res.2) ∧ DeclOk w.file res := by
  unfold readDecl
  simp only [declProductions, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq
  · obtain ⟨x, hx⟩ := h.hasLeaf hq .ident (by decide +kernel)
    simp only [hq, String.reduceBEq, ↓reduceIte, hx]
    exact ⟨readFn w n x, _, rfl, readFn_ok h hq (h.word hx)⟩
  · obtain ⟨x, hx⟩ := h.hasLeaf hq .typeid (by decide +kernel)
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx]
    exact ⟨readStruct w n x, _, rfl, readStruct_ok h (h.word hx)⟩
  · obtain ⟨x, hx⟩ := h.hasLeaf hq .typeid (by decide +kernel)
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx]
    exact ⟨readEnum w n x, _, rfl, readEnum_ok h (h.word hx)⟩
  · obtain ⟨x, hx⟩ := h.hasLeaf hq .typeid (by decide +kernel)
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx]
    exact ⟨readInterface w n x, _, rfl, readInterface_ok h (h.word hx)⟩
  · obtain ⟨x, hx⟩ := h.hasLeaf hq .typeid (by decide +kernel)
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx]
    exact ⟨readBinding w n x, _, rfl, readBinding_ok h hq (h.word hx)⟩
  · obtain ⟨x, hx⟩ := h.hasLeaf hq .ident (by decide +kernel)
    simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx]
    exact ⟨readConst w n x, _, rfl, readConst_ok h hq (h.word hx)⟩

/-- An item is one declaration, one alias or the heap declaration, with or
without `public` before it. -/
theorem item_node {item : Tree} (h : Good item) (hq : item.prod = "item") :
    ∃ n, item.kids.filter (·.prod != "") = [n] ∧ Good n ∧
      n.prod ∈ "alias_decl" :: "heap_decl" :: declProductions := by
  obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [r "alias_decl",
    .seq [k "public", .alt [r "fn_decl", r "struct_decl", r "enum_decl", r "interface_decl", r "binding_decl", r "const_decl"]],
    r "fn_decl", r "struct_decl", r "enum_decl", r "interface_decl", r "binding_decl", r "const_decl", r "heap_decl"])
    (by decide +kernel)
  have one : ∃ pre q ls, ks = pre ++ [.node q ls] ∧ pre.filter (·.prod != "") = [] ∧
      q ∈ "alias_decl" :: "heap_decl" :: declProductions := by
    obtain ⟨y, hy, hs⟩ := inv_alt s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inl =>
      obtain ⟨t, b, rfl, _, hb⟩ := seq_term hs
      obtain ⟨a, b, rfl, ha, hb⟩ := inv_seqCons hb
      cases inv_seqNil hb
      obtain ⟨z, hz, hh⟩ := inv_alt ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨_, ls, rfl, _, _⟩ := inv_ref hh <;>
        exact ⟨[.leaf t], _, ls, rfl, rfl, by decide⟩
    all_goals
      obtain ⟨_, ls, rfl, _, _⟩ := inv_ref hs
      exact ⟨[], _, ls, rfl, rfl, by decide⟩
  obtain ⟨pre, q, ls, rfl, none', hq'⟩ := one
  have ne : q ≠ "" := by
    intro e
    rw [e] at hq'
    exact absurd hq' (by decide)
  refine ⟨.node q ls, ?_, h.kid (by simp [Tree.kids]) ne, hq'⟩
  show (pre ++ [Tree.node q ls]).filter _ = _
  rw [List.filter_append, none']
  simp [Tree.prod, ne]

theorem untyped_decl {d : DeclView} (h : d.typing = []) : d.untyped = d := by
  cases d
  cases h
  rfl

/-- What `itemOf` gives an item, whatever the item is. -/
theorem itemOf_ok {f : FileId} {item : Tree} (h : ItemSyntax item) :
    Fine f (itemOf f item).2 ∧ ((∃ s, (itemOf f item).1 = .heap s) ∨
      (∃ a, (itemOf f item).1 = .aliasItem a ∧ L3.SourceRecord.aliasClass a = true) ∨
      ∃ d, (itemOf f item).1 = .decl d ∧ DeclOk f (d, (itemOf f item).2)) := by
  obtain ⟨good, prod⟩ := good_item h
  obtain ⟨n, one, gn, hq⟩ := item_node good prod
  unfold itemOf
  dsimp only
  rw [one]
  dsimp only
  rcases List.mem_cons.mp hq with hq | hq
  · obtain ⟨a, ea, em, cls⟩ := readAlias_ok (w := { file := f, role := .signature }) gn hq
    simp only [hq, beq_self_eq_true, ↓reduceIte, ea, em]
    exact ⟨fine_empty _, .inr (.inl ⟨a, rfl, cls⟩)⟩
  · rcases List.mem_cons.mp hq with hq | hq
    · simp only [hq, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fine_empty _, .inl ⟨_, rfl⟩⟩
    · obtain ⟨res, m, e, ok⟩ := readDecl_ok (w := { file := f, role := .signature }) gn hq
      have a : (n.prod == "alias_decl") = false ∧ (n.prod == "heap_decl") = false := by
        simp only [declProductions, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with hq | hq | hq | hq | hq | hq <;> rw [hq] <;> decide
      simp only [a.1, a.2, Bool.false_eq_true, ↓reduceIte, e]
      exact ⟨ok.fine, .inr (.inr ⟨_, rfl, ok.sites m (writes item "public") _⟩)⟩

/-- Every item's record is in the source format, whatever the item writes. -/
theorem readItem_format (f : FileId) (n : Tree) (h : ItemSyntax n) : ItemFormat f (readItem f n) := by
  obtain ⟨fine, kinds⟩ := itemOf_ok (f := f) h
  unfold readItem
  dsimp only
  generalize itemOf f n = res at fine kinds ⊢
  obtain ⟨view, m⟩ := res
  rcases kinds with ⟨s, e⟩ | ⟨a, e, cls⟩ | ⟨d, e, ok⟩ <;> dsimp only at e <;> subst e
  · exact ⟨rfl, fine.uses, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
      fun _ e => (by cases e)⟩
  · exact ⟨rfl, fine.uses, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e; exact cls),
      fun _ e => (by cases e)⟩
  · refine ⟨congrArg ItemView.decl (untyped_decl ok.untyped), fine.uses, fun _ e => ?_, fun _ e => ?_,
      fun _ e => (by cases e), fun _ e r hr => ?_⟩
    · cases e
      exact shape_of ok.shape
    · cases e
      exact ok.kinds
    · cases e
      exact paths_of (ok.covers r hr)

/-- What an item leaves unread is the
entry former: no other form of the grammar is without an arm. -/
theorem unread_reported (f : FileId) (n : Tree) (h : ItemSyntax n) : ∀ u ∈ unreadIn f n,
    u.form = .entryPlace := by
  intro u hu
  have own := (itemOf_ok (f := f) h).1.unread u hu
  unfold Reported at own
  split at own
  · rename_i e; exact e
  · exact own.elim

end Kernel.ReadRecords
