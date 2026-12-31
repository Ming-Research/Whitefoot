module

public import Whitefoot.TypeProof.ExpansionRuns
public import Whitefoot.TypeProof.InputCalls
public import Whitefoot.TypeProof.RecursionGraph

/-! # FN-6's readers on a module's restricted input (#1561)

The written graph reads a declaration through the full argument reader
(`FullArguments.read`), the callee each call names, the groups its header
introduces and the scopes of the bindings it names. At a declaration the
input keeps (`Kept`), each of these reads the same in the restricted
program as in the original. `FullArguments.read` is the fuel-free relation
`Expands` (`FullArguments.reads`), which carries over between a scope and
its reading in the other program (`ReadPair`) token by token, since every
token a kept declaration writes is covered in its record. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclRef DeclView Generic Site TyW WTok CallW)
open InputTyping (calleeUse typeNamed)
open TypingState (Returns returnsPure returnsAfter)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Streams a kept declaration writes -/

/-- A stream some raw item of a declaration writes. -/
def RawW (d : DeclView) (w : TyW) : Prop := ∃ pt s, (pt, w, s) ∈ rawItems d

theorem RawW.cov (fmt : SourceFormat p) {o : NameScope} (ko : Kept pr l3 p m o) {w : TyW}
    (h : RawW o.d w) : ∀ t ∈ w, TokCov o.f (p.view o.f) t := by
  obtain ⟨pt, s, hx⟩ := h
  exact kept_items fmt ko pt w s hx

section Raw
variable {d : DeclView}

theorem raw_written {x : Point × TyW × Site} (h : x ∈ d.writtenTypes) : RawW d x.2.1 :=
  ⟨x.1, x.2.2, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h))))⟩

theorem raw_formal {w : TyW} (h : w ∈ formalTypes d) : RawW d w :=
  ⟨none, d.site, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, h, rfl⟩)))))⟩

theorem raw_member {mem : Modules.MemberView} (hm : mem ∈ d.members) {w : TyW}
    (hw : w ∈ signatureTypes mem.sig) : RawW d w :=
  ⟨none, mem.site, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨mem, hm, List.mem_map.mpr ⟨w, hw, rfl⟩⟩))))⟩

theorem raw_entry {e : Modules.BindEntry} (he : e ∈ d.entries) {w : TyW}
    (hw : w ∈ e.qualifier ++ e.targs) : RawW d w :=
  ⟨none, e.site, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)))⟩

theorem raw_binds {q : Modules.Path} {args : List TyW} (hb : d.bindsTo = some (q, args)) {w : TyW}
    (hw : w ∈ args) : RawW d w :=
  ⟨none, d.site, by simp [rawItems, nonInitializerItems, hb, hw]⟩

theorem raw_init {c : CallW} (hc : c ∈ d.initializerCalls) :
    RawW d (.name c.callee c.bare.length :: c.bare.flatten) :=
  ⟨none, c.site, List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩

theorem raw_call {j : Nat} {c : CallW} (hc : (j, c) ∈ d.writtenCalls) {w : TyW}
    (hw : w ∈ c.bare ++ c.targs) : RawW d w :=
  raw_written (x := (some j, w, c.site))
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(j, c), hc, List.mem_map.mpr ⟨w, hw, rfl⟩⟩))

theorem raw_params {x : Modules.Param} (h : x ∈ d.header.params ++ d.header.results) : RawW d x.ty :=
  raw_written (x := (none, x.ty, d.site)) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x, h, rfl⟩))))))

theorem raw_constGeneric {g : Generic} (h : g ∈ d.header.generics.filter (·.kind == "const")) :
    RawW d g.ty :=
  raw_written (x := (none, g.ty, d.site)) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨g, h, rfl⟩))))))

theorem raw_field {fl : Modules.FieldView} (h : fl ∈ d.fields) : RawW d fl.ty :=
  raw_written (x := (none, fl.ty, fl.site)) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨fl, h, rfl⟩)))))

theorem raw_constTy {x : Point × TyW × Site}
    (h : x ∈ (if d.constTy.isEmpty then [] else [((none : Point), d.constTy, d.site)])) :
    RawW d x.2.1 :=
  raw_written (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

/-- A signature root's type is a formal's or a member's raw item. -/
theorem raw_sigRoot {y : Site × Modules.Param × Bool} (h : y ∈ d.signatureTypeRoots) :
    RawW d y.2.1.ty := by
  have param : ∀ (site : Site) (sig : Modules.FnSigW),
      y ∈ (sig.params.map fun x => (site, x, false)) ++ (sig.results.map fun x => (site, x, true)) →
      y.2.1.ty ∈ signatureTypes sig := by
    intro site sig hy
    unfold signatureTypes
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact List.mem_map.mpr ⟨x, List.mem_append_right _ hx, rfl⟩
  unfold Modules.DeclView.signatureTypeRoots at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨sig, hs, h⟩ := List.mem_flatMap.mp h
    exact raw_formal (List.mem_flatMap.mpr ⟨sig, hs, param _ _ h⟩)
  · obtain ⟨mem, hm, h⟩ := List.mem_flatMap.mp h
    exact raw_member hm (param _ _ h)

/-- A header root other than the binding's application is a whole raw
stream. -/
theorem raw_headerRest {x : Point × TyW × Site}
    (h : x ∈ ((d.header.params ++ d.header.results).map fun x => ((none : Point), x.ty, d.site)) ++
      ((d.signatureTypeRoots.map fun (site, p, _) => ((none : Point), p.ty, site)) ++
      ((d.fields.map fun f => ((none : Point), f.ty, f.site)) ++
      (if d.constTy.isEmpty then [] else [((none : Point), d.constTy, d.site)])))) :
    RawW d x.2.1 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact raw_params hy
  rcases List.mem_append.mp h with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact raw_sigRoot hy
  rcases List.mem_append.mp h with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact raw_field hy
  · exact raw_constTy h

/-- The roots after the applications: const parameters' types and literal
suffixes, whole raw streams. -/
theorem raw_late {x : Point × TyW × Site}
    (h : x ∈ ((d.header.generics.filter (·.kind == "const")).map fun g => ((none : Point), g.ty, d.site)) ++
      (Modules.indexed d.stmts).flatMap fun (i, s) =>
        s.literalAtoms.filterMap fun
          | .lit _ sfx site => if sfx.isEmpty then none else some (some i, sfx, site)
          | _ => none) :
    RawW d x.2.1 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact raw_constGeneric hg
  · obtain ⟨⟨i, s⟩, hi, hx⟩ := List.mem_flatMap.mp h
    exact raw_written (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(i, s), hi, List.mem_append_left _ hx⟩)))

/-- Past its synthetic head, every application root is raw tokens. -/
theorem raw_appTail {x : Point × TyW × Site} (h : x ∈ d.applicationRoots) :
    ∀ t ∈ x.2.1.tail, ∃ w, RawW d w ∧ t ∈ w := by
  intro t ht
  unfold Modules.DeclView.applicationRoots at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  rcases List.mem_append.mp h with h | h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact ⟨_, raw_init hc, List.mem_cons_of_mem _ ht⟩
  · obtain ⟨⟨i, c⟩, hc, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · split at h
      · cases h
      · rw [List.mem_singleton.mp h] at ht
        obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
        exact ⟨w, raw_call hc (List.mem_append_right _ hw), htw⟩
    · split at h
      · cases h
      · rw [List.mem_singleton.mp h] at ht
        obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
        exact ⟨w, raw_call hc (List.mem_append_left _ hw), htw⟩
  · obtain ⟨⟨i, s⟩, hi, h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · next q args _ _ _ _ hk =>
      rw [List.mem_singleton.mp h] at ht
      obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
      refine ⟨w, raw_written (x := (some i, w, s.site)) ?_, htw⟩
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i, s), hi, ?_⟩))
      refine List.mem_append_right _ ?_
      simp only [hk]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    · cases h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
    exact ⟨w, raw_entry he hw, htw⟩

/-- The tokens after the head of every const root are raw tokens. -/
theorem raw_rootTail {x : Point × TyW × Site} (h : x ∈ d.constRoots) :
    ∀ t ∈ x.2.1.tail, ∃ w, RawW d w ∧ t ∈ w := by
  intro t ht
  have whole : RawW d x.2.1 → ∃ w, RawW d w ∧ t ∈ w :=
    fun hr => ⟨_, hr, List.mem_of_mem_tail ht⟩
  unfold Modules.DeclView.constRoots at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  rcases List.mem_append.mp h with h | h
  rcases List.mem_append.mp h with h | h
  · unfold Modules.DeclView.constHeader Modules.DeclView.constHeaderPrefix at h
    simp only [List.append_assoc] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨q, args⟩, hb, rfl⟩ := List.mem_map.mp h
      have hb' : d.bindsTo = some (q, args) := Option.mem_toList.mp hb
      obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
      exact ⟨w, raw_binds hb' hw, htw⟩
    · exact whole (raw_headerRest h)
  · exact raw_appTail h t ht
  · exact whole (raw_late (List.mem_append_left _ h))
  · exact whole (raw_late (List.mem_append_right _ h))

private theorem get_left {α : Type} {l₁ l₂ : List α} {i : Nat} {x : α} (h : (l₁ ++ l₂)[i]? = some x)
    (lt : i < l₁.length) : l₁[i]? = some x := by
  rwa [List.getElem?_append_left lt] at h

private theorem get_right {α : Type} {l₁ l₂ : List α} {i : Nat} {x : α} (h : (l₁ ++ l₂)[i]? = some x)
    (le : l₁.length ≤ i) : l₂[i - l₁.length]? = some x := by
  rwa [List.getElem?_append_right le] at h

/-- A type root other than a binding's application is a whole raw stream. -/
theorem raw_typeRoot {root : Nat} {x : Point × TyW × Site} (h : d.constRoots[root]? = some x)
    (ht : d.isTypeRoot root = true) (hb : root ≠ 0 ∨ d.bindsTo = none) : RawW d x.2.1 := by
  simp only [Modules.DeclView.isTypeRoot, Bool.or_eq_true, decide_eq_true_eq] at ht
  unfold Modules.DeclView.constRoots at h
  dsimp only at h
  rcases ht with lt | ge
  · have h1 := get_left (get_left (get_left h (by simp only [List.length_append]; omega))
      (by simp only [List.length_append]; omega)) lt
    unfold Modules.DeclView.constHeader Modules.DeclView.constHeaderPrefix at h1
    simp only [List.append_assoc] at h1
    have h2 := get_right h1 (by
      cases hbt : d.bindsTo with
      | none => simp
      | some v =>
        rcases hb with hb | hb
        · simp <;> omega
        · rw [hbt] at hb
          cases hb)
    exact raw_headerRest (List.mem_of_getElem? h2)
  · simp only [List.append_assoc] at h
    have h1 := get_right (get_right h (by omega)) (by omega)
    exact raw_late (List.mem_of_getElem? h1)

end Raw

/-- The tokens a type application at a const root reads are covered. -/
theorem root_cov (fmt : SourceFormat p) {o : NameScope} (ko : Kept pr l3 p m o) {root : Nat}
    {pt : Point} {ts : TyW} {s : Site} (hr : o.d.constRoots[root]? = some (pt, ts, s)) {tok : Nat}
    (hc : tok ≠ 0 ∨ (o.d.isTypeRoot root = true ∧ (root ≠ 0 ∨ o.d.bindsTo = none))) :
    ∀ t ∈ ts.drop tok, TokCov o.f (p.view o.f) t := by
  intro t ht
  rcases hc with hc | ⟨typ, hb⟩
  · cases ts with
    | nil => simp at ht
    | cons a rest =>
      obtain ⟨k, rfl⟩ : ∃ k, tok = k + 1 := ⟨tok - 1, by omega⟩
      have ht' : t ∈ rest := List.mem_of_mem_drop (show t ∈ rest.drop k from ht)
      obtain ⟨w, hw, htw⟩ := raw_rootTail (List.mem_of_getElem? hr) t ht'
      exact RawW.cov fmt ko hw t htw
  · exact RawW.cov fmt ko (raw_typeRoot hr typ hb) t (List.mem_of_mem_drop ht)

/-! ## Callees -/

theorem resolve_eq {a b : TCtx} {pt : Point} {c : CallW}
    (d : a.sc.d = b.sc.d) (l : a.sc.l3 = b.sc.l3) (std : a.sc.p.stdRoot = b.sc.p.stdRoot)
    (typeUse : typeNamed c = true →
      Kernel.lookup a.sc (typeCalleeUse c.callee pt c.member c.site) =
        Kernel.lookup b.sc (typeCalleeUse c.callee pt c.member c.site))
    (fnUse : typeNamed c = false → Kernel.lookup a.sc (calleeUse c pt) = Kernel.lookup b.sc (calleeUse c pt))
    (source : typeNamed c = false → ∀ r dv cls,
      Kernel.lookup b.sc (calleeUse c pt) = .ok (.target (.decl r dv) cls) →
      declSource a.sc.p r dv = declSource b.sc.p r dv) :
    resolveCallee a pt c = resolveCallee b pt c := by
  unfold resolveCallee
  dsimp only
  split
  · rename_i h
    rw [InputTyping.typeCalleeEq (typeUse (by simpa [typeNamed] using h)) std]
  · rename_i h
    have hf : typeNamed c = false := by simpa [typeNamed] using h
    have hu := fnUse hf
    simp only [calleeUse] at hu
    simp only [hu, d, l]
    split
    all_goals first
      | rfl
      | rw [source hf _ _ _ ‹_›]

theorem callee_eq {x y : NameScope} {pt : Point} {c : CallW}
    (d : x.d = y.d) (l : x.l3 = y.l3) (std : x.p.stdRoot = y.p.stdRoot)
    (typeUse : typeNamed c = true →
      Kernel.lookup x (typeCalleeUse c.callee pt c.member c.site) =
        Kernel.lookup y (typeCalleeUse c.callee pt c.member c.site))
    (fnUse : typeNamed c = false → Kernel.lookup x (calleeUse c pt) = Kernel.lookup y (calleeUse c pt))
    (source : typeNamed c = false → ∀ r dv cls,
      Kernel.lookup y (calleeUse c pt) = .ok (.target (.decl r dv) cls) →
      declSource x.p r dv = declSource y.p r dv) :
    Discovery.callee x pt c = Discovery.callee y pt c := by
  simp only [Discovery.callee]
  rw [resolve_eq (a := TCtx.of x (Inventory.ofProgram x.pr x.l3 x.p))
    (b := TCtx.of y (Inventory.ofProgram y.pr y.l3 y.p)) d l std typeUse fnUse source]

/-- A callee resolved in the lexical domain is never a construction. -/
theorem lexical_callee (cx : TCtx) (pt : Point) (c : CallW) (hf : typeNamed c = false) :
    Returns (resolveCallee cx pt c) (fun r => ∀ d v, r ≠ some (.construct d v)) := by
  unfold resolveCallee
  have h : (c.member.isSome || isTypeSpelling ((c.callee.comps.getLast?).getD "")) = false := hf
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  repeat' first
    | exact returnsPure (fun _ _ e => by cases e)
    | with_reducible refine returnsAfter (fun _ => ?_)
    | split

theorem std_onto {o : NameScope} (ko : Kept pr l3 p m o) :
    (onto (read p m).program o).p.stdRoot = o.p.stdRoot := by
  rw [ko.p_eq]
  exact readStd p m

theorem calleeW_onto (look : Lookups pr l3 p m) (fmt : SourceFormat p) {o : NameScope}
    (ko : Kept pr l3 p m o) {j : Nat} {c : CallW} (hc : (j, c) ∈ o.d.writtenCalls) :
    Discovery.callee (onto (read p m).program o) (some j) c = Discovery.callee o (some j) c := by
  have cc := call_cov fmt (mem_moduleDecls (retained_decl ko.ret)).2 hc
  refine callee_eq rfl rfl (std_onto ko) (fun ht => lookup_onto look ko (type_cov (cc.1 ht)))
    (fun hf => lookup_onto look ko (cc.2 hf)) ?_
  intro hf r dv cls hl
  -- A callee and a function argument share the domain, admitted classes and path.
  have reach := target_reached look ko (u := calleeUse c (some j)) (cc.2 hf) hl
  rw [ko.p_eq]
  exact reach.1

/-- An initializer's callee is read alike, or is a construction in neither. -/
theorem calleeI_onto (look : Lookups pr l3 p m) (fmt : SourceFormat p) {o : NameScope}
    (ko : Kept pr l3 p m o) {c : CallW} (hc : c ∈ o.d.initializerCalls) :
    Discovery.callee (onto (read p m).program o) none c = Discovery.callee o none c ∨
      ((∀ d v, Discovery.callee (onto (read p m).program o) none c ≠ some (.construct d v)) ∧
        ∀ d v, Discovery.callee o none c ≠ some (.construct d v)) := by
  cases ht : typeNamed c with
  | true =>
    left
    have tok := RawW.cov fmt ko (raw_init hc) _ List.mem_cons_self
    have gc := group_tok tok none default
    refine callee_eq rfl rfl (std_onto ko) (fun _ => lookup_onto look ko (type_cov gc))
      (fun hf => absurd (ht.symm.trans hf) (by decide)) (fun hf => absurd (ht.symm.trans hf) (by decide))
  | false =>
    right
    refine ⟨fun d v => ?_, fun d v => ?_⟩
    · unfold Discovery.callee
      exact (lexical_callee _ none c ht).run {} d v
    · unfold Discovery.callee
      exact (lexical_callee _ none c ht).run {} d v

theorem memberApp_onto (look : Lookups pr l3 p m) {o : NameScope} (ko : Kept pr l3 p m o)
    (r : DeclRef) (c : CallW) (pt : Point) :
    memberApp (onto (read p m).program o) r c pt = memberApp o r c pt := by
  simp only [memberApp, introductionOf_onto look ko, introductions_onto look ko, onto_d]

theorem binders_onto (look : Lookups pr l3 p m) {o : NameScope} (ko : Kept pr l3 p m o) (name : String) :
    Discovery.binders (onto (read p m).program o) name = Discovery.binders o name := by
  simp only [Discovery.binders, fnBinders_onto look ko]

/-! ## The discovery of written uses -/

section Discovery
variable (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
  {o : NameScope} (ko : Kept pr l3 p m o)

private theorem fm_congr {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      fm_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem positions_eq {α β : Type} {xs : List α} {f g : Nat → α → List β}
    (h : ∀ i a, xs[i]? = some a → f i a = g i a) :
    Discovery.positions xs f = Discovery.positions xs g := by
  unfold Discovery.positions
  apply fm_congr
  intro i _
  cases hx : xs[i]? with
  | none => rfl
  | some a => exact h i a hx

include look fmt sp ko

omit fmt sp in
theorem referent_onto (pt : Point) (s : Site) :
    ∀ {w : TyW}, (∀ t ∈ w, TokCov o.f (p.view o.f) t) →
      referentItems (onto (read p m).program o) pt s w = referentItems o pt s w
  | .name q k :: rest, cov => by
    simp only [referentItems, lookup_onto look ko (name_covered (cov _ List.mem_cons_self) pt s)]
  | [], _ => rfl
  | .run :: _, _ => rfl
  | .prim _ :: _, _ => rfl
  | .const _ :: _, _ => rfl
  | .fnArg _ _ _ :: _, _ => rfl

omit look fmt sp ko in
theorem referent_sub (sc : NameScope) (pt : Point) (s : Site) :
    ∀ (w : TyW), ∀ v ∈ referentItems sc pt s w, ∀ t ∈ v, t ∈ w
  | .run :: rest, v, hv, t, ht => by
    simp only [referentItems, List.mem_singleton] at hv
    subst hv
    exact List.mem_cons_of_mem _ ht
  | .name q k :: rest, v, hv, t, ht => by
    simp only [referentItems] at hv
    split at hv
    · split at hv
      · rename_i items heq
        exact List.mem_cons_of_mem _ ((take_sub _ _ _ heq).2 v hv t ht)
      · rw [List.mem_singleton.mp hv] at ht
        exact ht
    · rw [List.mem_singleton.mp hv] at ht
      exact ht
  | [], v, hv, t, ht => by
    simp only [referentItems, List.mem_singleton] at hv
    subst hv
    exact ht
  | .prim _ :: _, v, hv, t, ht => by
    simp only [referentItems, List.mem_singleton] at hv
    subst hv
    exact ht
  | .const _ :: _, v, hv, t, ht => by
    simp only [referentItems, List.mem_singleton] at hv
    subst hv
    exact ht
  | .fnArg _ _ _ :: _, v, hv, t, ht => by
    simp only [referentItems, List.mem_singleton] at hv
    subst hv
    exact ht

theorem written_items_onto {pt : Point} {s : Site} {w : TyW} (cov : ∀ t ∈ w, TokCov o.f (p.view o.f) t) :
    Discovery.items FullArguments.read (onto (read p m).program o) pt s w =
      Discovery.items FullArguments.read o pt s w := by
  unfold Discovery.items
  rw [referent_onto look ko pt s cov,
    read_onto look fmt sp ko (fun v hv t ht => cov t (referent_sub o pt s w v hv t ht))]

theorem targets_onto {i : Nat} {c : CallW} (hc : (i, c) ∈ o.d.writtenCalls) :
    Discovery.targets FullArguments.read (onto (read p m).program o) i c =
      Discovery.targets FullArguments.read o i c := by
  have cov := written_call_cov fmt ko hc
  have hr : FullArguments.read (onto (read p m).program o) (some i) c.site c.targs =
      FullArguments.read o (some i) c.site c.targs :=
    read_onto look fmt sp ko (fun w hw => cov w (List.mem_append_right _ hw))
  unfold Discovery.targets
  rw [calleeW_onto look fmt ko hc, hr]
  simp only [binders_onto look ko, memberApp_onto look ko, onto_l3] <;> rfl

theorem calls_onto :
    Discovery.calls FullArguments.read (onto (read p m).program o) =
      Discovery.calls FullArguments.read o := by
  unfold Discovery.calls
  rw [onto_d]
  apply fm_congr
  intro ic hic
  obtain ⟨i, c⟩ := ic
  dsimp only
  rw [targets_onto look fmt sp ko hic]

theorem written_onto :
    Discovery.written FullArguments.read (onto (read p m).program o) =
      Discovery.written FullArguments.read o := by
  unfold Discovery.written
  simp only [onto_d]
  apply fm_congr
  intro x hx
  have cov : ∀ t ∈ x.2.1, TokCov o.f (p.view o.f) t := by
    rcases List.mem_append.mp hx with hx | hx
    · unfold expansionItems at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact kept_items fmt ko x.1 x.2.1 x.2.2 (List.mem_append_left _ hx)
      · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact init_cov fmt ko hc w hw
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact entry_cov fmt ko _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  rw [written_items_onto look fmt sp ko cov]

omit fmt sp in
theorem groupScope_some {g : Generic} (hg : g ∈ o.d.header.generics) {a : DeclRef × NameScope}
    (hs : groupScope o g = some a) :
    groupScope (onto (read p m).program o) g = some (a.1, onto (read p m).program a.2) := by
  rw [groupScope_onto look ko hg, hs] <;> rfl

theorem memberInputs_onto :
    Discovery.memberInputs FullArguments.read (onto (read p m).program o) =
      Discovery.memberInputs FullArguments.read o := by
  unfold Discovery.memberInputs
  simp only [onto_d]
  apply fm_congr
  intro mem hmem
  apply fm_congr
  intro w hw
  exact written_items_onto look fmt sp ko (RawW.cov fmt ko (raw_member hmem hw))

theorem members_onto :
    Discovery.members FullArguments.read (onto (read p m).program o) =
      Discovery.members FullArguments.read o := by
  unfold Discovery.members
  simp only [onto_d]
  apply positions_eq
  intro gi g hg
  have mem : g ∈ o.d.header.generics := List.mem_of_getElem? hg
  rw [forwards_onto look ko]
  cases hs : groupScope o g with
  | none => simp only [groupScope_onto look ko mem, hs, Option.map, Discovery.through]
  | some a =>
    rw [groupScope_some look ko mem hs]
    simp only [Discovery.through]
    rw [memberInputs_onto look fmt sp (groupScope_kept look ko mem hs)]

omit look fmt sp ko in
theorem constructs_nil {sc : NameScope} {pt : Point} {c : CallW}
    (h : ∀ d v, Discovery.callee sc pt c ≠ some (.construct d v)) :
    Discovery.constructs FullArguments.read sc pt c = [] := by
  unfold Discovery.constructs
  split
  · next d v hd => exact absurd hd (h d v)
  · rfl

omit look fmt sp ko in
theorem constructs_eq {x y : NameScope} {pt : Point} {c : CallW}
    (hc : Discovery.callee x pt c = Discovery.callee y pt c ∨
      ((∀ d v, Discovery.callee x pt c ≠ some (.construct d v)) ∧
        ∀ d v, Discovery.callee y pt c ≠ some (.construct d v)))
    (hr : FullArguments.read x pt c.site c.bare = FullArguments.read y pt c.site c.bare) :
    Discovery.constructs FullArguments.read x pt c = Discovery.constructs FullArguments.read y pt c := by
  rcases hc with e | ⟨nx, ny⟩
  · unfold Discovery.constructs
    rw [e, hr]
  · rw [constructs_nil nx, constructs_nil ny]

theorem constructions_onto :
    Discovery.constructions FullArguments.read (onto (read p m).program o) =
      Discovery.constructions FullArguments.read o := by
  unfold Discovery.constructions Discovery.constructionSites
  simp only [onto_d]
  apply fm_congr
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨⟨j, c⟩, hic, rfl⟩ := List.mem_map.mp hx
    dsimp only
    rw [constructs_eq (.inl (calleeW_onto look fmt ko hic))
      (read_onto look fmt sp ko (fun w hw => written_call_cov fmt ko hic w (List.mem_append_left _ hw)))]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    dsimp only
    rw [constructs_eq (calleeI_onto look fmt ko hc) (read_onto look fmt sp ko (init_cov fmt ko hc))]

theorem uses_onto :
    Discovery.uses FullArguments.read (onto (read p m).program o) =
      Discovery.uses FullArguments.read o := by
  simp only [Discovery.uses, calls_onto look fmt sp ko, members_onto look fmt sp ko,
    written_onto look fmt sp ko, constructions_onto look fmt sp ko, onto_d]

end Discovery

/-! ## Supplying types and calls -/

theorem tokenPlaces_eq {x y : NameScope} {root : Nat} {pt : Point} {s : Site} {tok : Nat}
    {q : Modules.Path} {n : Nat} {rest : TyW} (hd : x.d = y.d)
    (hr : (tok ≠ 0 ∨ (y.d.isTypeRoot root = true ∧ (root ≠ 0 ∨ y.d.bindsTo = none))) →
      groupTarget x pt s q = groupTarget y pt s q ∧
      ∀ items r', takeItems (rest.length + 1) n rest = some (items, r') → ∀ o',
        FullArguments.read x pt o' [.name q n :: items.flatten] =
          FullArguments.read y pt o' [.name q n :: items.flatten]) :
    WrittenGraph.tokenPlaces x root pt s tok (.name q n :: rest) =
      WrittenGraph.tokenPlaces y root pt s tok (.name q n :: rest) := by
  simp only [WrittenGraph.tokenPlaces, hd]
  split
  · next hc =>
    obtain ⟨hg, hread⟩ := hr hc
    rw [hg]
    cases ht : takeItems (rest.length + 1) n rest with
    | none => cases groupTarget y pt s q <;> rfl
    | some pr' =>
      obtain ⟨items, r'⟩ := pr'
      cases groupTarget y pt s q with
      | some t => rfl
      | none => simp only [hread items r' ht]
  · rfl

section Places
variable (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m)
  {o : NameScope} (ko : Kept pr l3 p m o)
include look fmt sp ko

theorem tokenPlaces_onto {root : Nat} {pt : Point} {s : Site} {tok : Nat} {suffix : TyW}
    (cov : (tok ≠ 0 ∨ (o.d.isTypeRoot root = true ∧ (root ≠ 0 ∨ o.d.bindsTo = none))) →
      ∀ t ∈ suffix, TokCov o.f (p.view o.f) t) :
    WrittenGraph.tokenPlaces (onto (read p m).program o) root pt s tok suffix =
      WrittenGraph.tokenPlaces o root pt s tok suffix := by
  match suffix, cov with
  | .name q n :: rest, cov =>
    refine tokenPlaces_eq rfl fun hc => ?_
    have c := cov hc
    have gc := group_tok (c _ List.mem_cons_self) pt s
    refine ⟨groupTarget_onto look ko gc, fun items r' ht o' => read_onto look fmt sp ko ?_⟩
    intro w hw t htw
    rw [List.mem_singleton.mp hw] at htw
    rcases List.mem_cons.mp htw with rfl | htw
    · exact c _ List.mem_cons_self
    · obtain ⟨v, hv, htv⟩ := List.mem_flatten.mp htw
      exact c t (List.mem_cons_of_mem _ ((take_sub _ _ _ ht).2 v hv t htv))
  | [], _ => rfl
  | .run :: _, _ => rfl
  | .prim _ :: _, _ => rfl
  | .const _ :: _, _ => rfl
  | .fnArg _ _ _ :: _, _ => rfl

theorem rootPlaces_onto :
    WrittenGraph.rootPlaces (onto (read p m).program o) = WrittenGraph.rootPlaces o := by
  funext root
  unfold WrittenGraph.rootPlaces
  simp only [onto_d]
  -- Reduce by the equations: `rfl` makes the kernel compare both sides'
  -- unreduced readers before it reduces `through`.
  cases hr : o.d.constRoots[root]? with
  | none => simp only [Discovery.through]
  | some x =>
    obtain ⟨pt, ts, s⟩ := x
    simp only [Discovery.through]
    apply fm_congr
    intro tok _
    exact tokenPlaces_onto look fmt sp ko (root_cov fmt ko hr)

theorem memberPlaces_onto :
    WrittenGraph.memberPlaces (onto (read p m).program o) = WrittenGraph.memberPlaces o := by
  unfold WrittenGraph.memberPlaces
  simp only [onto_d]
  apply positions_eq
  intro gi g hg
  have mem : g ∈ o.d.header.generics := List.mem_of_getElem? hg
  rw [forwards_onto look ko]
  cases hs : groupScope o g with
  | none => simp only [groupScope_onto look ko mem, hs, Option.map, Discovery.through]
  | some a =>
    rw [groupScope_some look ko mem hs]
    simp only [Discovery.through, onto_d, rootPlaces_onto look fmt sp (groupScope_kept look ko mem hs)]

theorem places_onto :
    WrittenGraph.places (onto (read p m).program o) = WrittenGraph.places o := by
  simp only [WrittenGraph.places, onto_d, rootPlaces_onto look fmt sp ko,
    memberPlaces_onto look fmt sp ko, calls_onto look fmt sp ko, constructions_onto look fmt sp ko]

theorem edgesOf_onto :
    WrittenGraph.edgesOf (onto (read p m).program o) = WrittenGraph.edgesOf o := by
  simp only [WrittenGraph.edgesOf, places_onto look fmt sp ko, uses_onto look fmt sp ko]

end Places

/-! ## Headers -/

theorem kinds_onto (look : Lookups pr l3 p m) {sc : NameScope} (h : Kept pr l3 p m sc)
    {gs : List Generic} (sub : ∀ g ∈ gs, g ∈ sc.d.header.generics) :
    (paramHeads (onto (read p m).program sc) gs).map ParamHead.kind = (paramHeads sc gs).map ParamHead.kind := by
  unfold paramHeads
  have mem : ∀ x ∈ Modules.indexed gs, x.2 ∈ sc.d.header.generics :=
    fun x hx => sub _ (List.of_mem_zip hx).2
  generalize Modules.indexed gs = xs at mem ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, g⟩ := x
    have hg : g ∈ sc.d.header.generics := mem _ List.mem_cons_self
    simp only [List.flatMap_cons, List.map_append]
    rw [ih (fun y hy => mem y (List.mem_cons_of_mem _ hy))]
    refine congrArg (· ++ _) ?_
    by_cases hi : (g.kind == "interface") = true
    · simp only [hi, ↓reduceIte]
      rw [groupScope_onto look h hg]
      cases groupScope sc g with
      | none => rfl
      | some a =>
        obtain ⟨r, isc⟩ := a
        simp only [Option.map_some, List.map_append, List.map_map]
        congr 1
        apply List.map_congr_left
        intro y _
        obtain ⟨j, b⟩ := y
        simp only [Function.comp_apply, onto_d]
        cases isc.d.header.generics[j]? with
        | none => rfl
        | some hdr => cases Modules.isTypeId b <;> rfl
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : (g.kind == "const") = true
      · simp only [hc, ↓reduceIte]
        rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem header_onto (look : Lookups pr l3 p m) {o : NameScope} (ko : Kept pr l3 p m o) :
    header (onto (read p m).program o) = header o := by
  unfold header
  rw [onto_d]
  exact kinds_onto look ko (fun _ hg => hg)

end Kernel.L3.ModuleInput
