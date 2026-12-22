import Whitefoot.TypeProof.BoundaryDecode
import Whitefoot.TypeProof.BoundaryGroups
import Whitefoot.TypeProof.ArgumentHeads
import Whitefoot.TypeProof.ModuleReports
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.ForwardedTokens

/-! # The scopes of an interface declaration and its definition (#1671)

MOD-15 compares two headers token by token, each name by the identity it has
in its own record or by the position of the generic binder it names. This file
reads one normalized name back into what the lookups of chapter 6 find for it,
so that two names with one image select one declaration, one binder position
or one constant in the two scopes.

The first half is about one declaration (`Side`): what its header's binders
are, that no alias and no declaration of its module takes a binder's spelling,
and which image each name has (`TypeImage`, `ConstImage`, `FnImage`). Only
this half unfolds `identity` and the text of a target. The second half
compares the images of two declarations of one module. -/

namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program DeclRef Generic Target WTok TyW NTok CTerm ConstW)

/-! ## The first letter of a name token -/

private theorem ascii_append : ∀ (bs : Bytes) (s : String),
    (bs.foldl (fun s b => s.push (Char.ofNat b)) s).toList = s.toList ++ bs.map Char.ofNat
  | [], s => by simp
  | b :: bs, s => by
    rw [List.foldl_cons, ascii_append bs]
    simp [String.toList_push]

private theorem ascii_cons (b : Nat) (bs : Bytes) :
    (asciiText (b :: bs)).toList = Char.ofNat b :: bs.map Char.ofNat := by
  unfold asciiText
  rw [ascii_append]
  simp

private theorem form_word {pos b n : Nat} {rest : Bytes} {sh : Shape}
    (h : formAt pos (b :: rest) = .token sh n) :
    (sh = .upper → isUpperByte b = true ∧ ∃ k, n = k + 1) ∧
      (sh = .lower → isLowerByte b = true ∧ ∃ k, n = k + 1) := by
  constructor <;> intro e <;> subst e <;> simp only [formAt] at h <;> (repeat' split at h) <;>
    first
      | (cases h; exact ⟨by assumption, _, rfl⟩)
      | (cases h; done)
      | contradiction

private theorem word_start : ∀ (fuel pos : Nat) (bs : Bytes) (ts : List Tok), formTokens fuel pos bs = .ok ts →
    ∀ t ∈ ts, ∀ _ : t.shape = .upper ∨ t.shape = .lower, ∃ b rest, t.text = asciiText (b :: rest) ∧
      (t.shape = .upper → isUpperByte b = true) ∧ (t.shape = .lower → isLowerByte b = true)
  | _, _, [], ts, h => by
    intro t ht
    simp only [formTokens] at h
    cases h
    cases ht
  | 0, _, _ :: _, _, h => by simp [formTokens] at h
  | fuel + 1, pos, b :: bs, ts, h => by
    intro t ht sh
    simp only [formTokens] at h
    split at h
    · cases h
    · split at h
      · cases h
        cases ht
      · exact word_start fuel _ _ ts h t ht sh
    · rename_i shape n form
      split at h
      · rename_i rest hr
        cases h
        rcases List.mem_cons.mp ht with rfl | later
        · have word := form_word form
          have pos' : ∃ k, n = k + 1 := by
            rcases sh with e | e
            · exact (word.1 e).2
            · exact (word.2 e).2
          obtain ⟨k, rfl⟩ := pos'
          exact ⟨b, bs.take k, by simp [List.take_succ_cons], fun e => (word.1 e).1, fun e => (word.2 e).1⟩
        · exact word_start fuel _ _ rest hr t later sh
      · cases h

private theorem upper_char : ∀ b, b < 128 → isUpperByte b = true → (Char.ofNat b).isUpper = true := by
  decide +kernel

private theorem lower_char : ∀ b, b < 128 → isLowerByte b = true → Char.ofNat b ≠ '#' := by
  decide +kernel

private theorem token_word {roles : List Terminal} {n : String} (h : SourceRecord.token roles n = true) :
    ∃ t : Tok, t.text = n ∧ roles.any (satisfies t) = true ∧
      (t.shape = .upper ∨ t.shape = .lower → ∃ b rest, n = asciiText (b :: rest) ∧
        (t.shape = .upper → isUpperByte b = true) ∧ (t.shape = .lower → isLowerByte b = true)) := by
  unfold SourceRecord.token at h
  split at h
  · rename_i t form
    obtain ⟨text, role⟩ := Bool.and_eq_true_iff.mp h
    have text' : t.text = n := eq_of_beq text
    refine ⟨t, text', role, fun sh => ?_⟩
    have := word_start _ _ _ _ form t (List.mem_singleton.mpr rfl) sh
    rwa [text'] at this
  · cases h

/-- A TYPEID starts with an uppercase letter. -/
theorem typeid_kind {n : String} (h : SourceRecord.token [.typeid] n = true) : Modules.isTypeId n = true := by
  obtain ⟨t, _, role, start⟩ := token_word h
  have sh : t.shape = .upper := by
    simpa [satisfies] using role
  obtain ⟨b, rest, text, up, _⟩ := start (.inl sh)
  have hb := up sh
  have lt : b < 128 := by
    simp only [isUpperByte, Bool.and_eq_true, decide_eq_true_eq] at hb
    omega
  simp [Modules.isTypeId, text, ascii_cons, upper_char b lt hb]

/-- An IDENT does not start with the sign that starts the name of an
introduction's function parameter. -/
theorem ident_start {n : String} (h : SourceRecord.token [.ident] n = true) :
    ∃ c cs, n.toList = c :: cs ∧ c ≠ '#' := by
  obtain ⟨t, _, role, start⟩ := token_word h
  have sh : t.shape = .lower := by
    simp [satisfies] at role
    exact role.1
  obtain ⟨b, rest, text, _, low⟩ := start (.inr sh)
  have hb := low sh
  have lt : b < 128 := by
    simp only [isLowerByte, Bool.and_eq_true, decide_eq_true_eq] at hb
    omega
  exact ⟨_, _, by rw [text, ascii_cons], lower_char b lt hb⟩

theorem ident_ne_empty {n : String} (h : SourceRecord.token [.ident] n = true) : n ≠ "" := by
  rintro rfl
  obtain ⟨c, cs, e, _⟩ := ident_start h
  simp at e

/-! ## The identities of two sorts of target differ -/

private theorem decl_start (n : ModId) (nm : String) :
    ∃ cs, (Modules.declarationKey n nm).toList = ':' :: cs := by
  simp only [Modules.declarationKey, String.toList_append, show ":".toList = [':'] from rfl,
    List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

private theorem prelude_start (s : String) : ∃ cs, ("prelude::" ++ s).toList = 'p' :: cs := by
  simp only [String.toList_append, show "prelude::".toList = 'p' :: "relude::".toList from by decide,
    List.cons_append]
  exact ⟨_, rfl⟩

theorem decl_ne_prelude (n : ModId) (nm s : String) : Modules.declarationKey n nm ≠ "prelude::" ++ s := by
  intro e
  obtain ⟨cs, h⟩ := decl_start n nm
  obtain ⟨cs', h'⟩ := prelude_start s
  rw [e, h'] at h
  simp at h

theorem decl_ne_upper {n : ModId} {nm s : String} (h : Modules.isTypeId s = true) :
    Modules.declarationKey n nm ≠ s := by
  rintro rfl
  obtain ⟨cs, e⟩ := decl_start n nm
  simp [Modules.isTypeId, e] at h

theorem prelude_ne_upper {t s : String} (h : Modules.isTypeId s = true) : "prelude::" ++ t ≠ s := by
  rintro rfl
  obtain ⟨cs, e⟩ := prelude_start t
  simp only [Modules.isTypeId, e, List.head?_cons] at h
  exact absurd h (by decide)

theorem prelude_inj {s t : String} (h : "prelude::" ++ s = "prelude::" ++ t) : s = t :=
  (String.append_right_inj "prelude::").mp h

/-! ## The names of a generic list -/

/-- The names a written type is read against, as `Modules.normalize` lists
them: a function parameter's is masked at its position. -/
def headerNames (gs : List Generic) : List String :=
  gs.flatMap fun g => if g.kind == "interface" then g.binders else if g.kind == "fn" then [""] else [g.name]

/-- One generic's names, each a type binder (`some true`), a const binder
(`some false`) or a masked function parameter (`none`). -/
def headerTag (g : Generic) : List (String × Option Bool) :=
  if g.kind == "interface" then g.binders.map fun b => (b, some (Modules.isTypeId b))
  else if g.kind == "fn" then [("", none)]
  else if g.kind == "const" then [(g.name, some false)]
  else [(g.name, some true)]

def headerTags (gs : List Generic) : List (String × Option Bool) := gs.flatMap headerTag

theorem headerNames_tags (gs : List Generic) : headerNames gs = (headerTags gs).map Prod.fst := by
  unfold headerNames headerTags
  rw [List.map_flatMap]
  congr 1
  funext g
  unfold headerTag
  by_cases hi : (g.kind == "interface") = true
  · simp [hi, Function.comp_def]
  · by_cases hf : (g.kind == "fn") = true
    · simp [hi, hf]
    · by_cases hc : (g.kind == "const") = true <;> simp [hi, hf, hc]

/-- The form GRAM-2 gives a generic of each kind. -/
theorem generic_token {g : Generic} (h : SourceRecord.genericParam g = true) :
    (g.kind = "" ∧ SourceRecord.token [.typeid] g.name = true) ∨
      (g.kind = "const" ∧ SourceRecord.token [.ident] g.name = true) ∨
      (g.kind = "fn" ∧ SourceRecord.token [.ident] g.name = true) ∨
      (g.kind = "interface" ∧ ∀ b ∈ g.binders, b ≠ "") := by
  have empty : (SourceRecord.token [.typeid, .ident] "" || concreteArg "") = false := by decide +kernel
  unfold SourceRecord.genericParam at h
  split at h
  · rename_i k _ _ _ _ _
    simp only [Bool.and_eq_true] at h
    exact .inl ⟨k, h.1⟩
  · rename_i k _ _ _ _ _
    simp only [Bool.and_eq_true] at h
    exact .inr (.inl ⟨k, h.1⟩)
  · rename_i k _ _ _ _ _
    simp only [Bool.and_eq_true, and_assoc] at h
    exact .inr (.inr (.inl ⟨k, h.1⟩))
  · rename_i k _ _ _ _ bs
    simp only [Bool.and_eq_true, and_assoc] at h
    refine .inr (.inr (.inr ⟨k, ?_⟩))
    rintro b hb rfl
    have ok := List.all_eq_true.mp h.2.2 "" hb
    rw [empty] at ok
    cases ok
  · cases h

/-- A type binder's spelling is a TYPEID and a const binder's is none. -/
theorem tag_kind {g : Generic} (h : SourceRecord.genericParam g = true) :
    ∀ e ∈ headerTag g, (e.2 = none → e.1 = "") ∧ ∀ v, e.2 = some v → Modules.isTypeId e.1 = v := by
  intro e he
  unfold headerTag at he
  rcases generic_token h with ⟨k, t⟩ | ⟨k, t⟩ | ⟨k, t⟩ | ⟨k, _⟩
  · simp [k] at he
    subst he
    exact ⟨fun x => by cases x, fun v x => by cases x; exact typeid_kind t⟩
  · simp [k] at he
    subst he
    exact ⟨fun x => by cases x, fun v x => by cases x; exact ForwardedTokens.ident_kind t⟩
  · simp [k] at he
    subst he
    exact ⟨fun _ => rfl, fun v x => by cases x⟩
  · simp only [k, beq_self_eq_true, ↓reduceIte] at he
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    exact ⟨fun x => (by cases x), fun v x => Option.some.inj x⟩

theorem tags_kind {d : DeclView} (shape : SourceRecord.shape d = true) (func : d.kind = .func) :
    ∀ e ∈ headerTags d.header.generics,
      (e.2 = none → e.1 = "") ∧ ∀ v, e.2 = some v → Modules.isTypeId e.1 = v := by
  intro e he
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp he
  exact tag_kind (generic_shape shape func hg) e h

private theorem filter_binders (v : Bool) : ∀ bs : List String,
    ((bs.map fun b => (b, some (Modules.isTypeId b))).filter (·.2 == some v)).map Prod.fst =
      bs.filter (Modules.isTypeId · == v)
  | [] => rfl
  | b :: bs => by
    have ih := filter_binders v bs
    simp only [List.map_cons, List.filter_cons]
    cases h : Modules.isTypeId b <;> cases v <;> simp_all

theorem constBinders_tags (gs : List Generic) :
    constBinders gs = ((headerTags gs).filter (·.2 == some false)).map Prod.fst := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have split : constBinders (g :: gs) = constBinders [g] ++ constBinders gs := constBinders_append [g] gs
    have tags : headerTags (g :: gs) = headerTag g ++ headerTags gs := rfl
    rw [split, tags, List.filter_append, List.map_append, ← ih]
    congr 1
    unfold headerTag
    by_cases hi : (g.kind == "interface") = true
    · simp only [hi, ↓reduceIte, filter_binders]
      simp [constBinders, hi]
    · by_cases hf : (g.kind == "fn") = true
      · have : g.kind = "fn" := eq_of_beq hf
        simp [constBinders, this]
      · by_cases hc : (g.kind == "const") = true <;> simp [constBinders, hi, hf, hc]

/-- The type binders are the names of one tag. -/
theorem typeBinders_tag {d : DeclView} (shape : SourceRecord.shape d = true) (func : d.kind = .func)
    {n : String} : n ∈ typeBinders d.header.generics ↔ (n, some true) ∈ headerTags d.header.generics := by
  unfold typeBinders headerTags
  simp only [List.mem_flatMap]
  refine exists_congr fun g => and_congr_right fun hg => ?_
  unfold headerTag
  rcases generic_token (generic_shape shape func hg) with ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩
  · simp [k]
  · simp [k]
  · simp [k]
  · simp only [k, beq_self_eq_true, ↓reduceIte, List.mem_filter, List.mem_map, Prod.mk.injEq,
      Option.some.injEq]
    constructor
    · rintro ⟨hb, up⟩
      exact ⟨n, hb, rfl, up⟩
    · rintro ⟨b, hb, rfl, up⟩
      exact ⟨hb, up⟩

theorem constBinders_tag {gs : List Generic} {n : String} :
    n ∈ constBinders gs ↔ (n, some false) ∈ headerTags gs := by
  rw [constBinders_tags]
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨mem, tag⟩ := List.mem_filter.mp he
    have : b = some false := by simpa using tag
    rwa [this] at mem
  · intro h
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

theorem indexOf_at {n : String} : ∀ {A : List (String × Option Bool)}, n ∈ A.map Prod.fst →
    ∃ v, A[Modules.indexOf n (A.map Prod.fst)]? = some (n, v)
  | [], h => by cases h
  | (a, v) :: A, h => by
    by_cases e : a = n
    · subst e
      exact ⟨v, by simp [Modules.indexOf]⟩
    · have tail : n ∈ A.map Prod.fst := by
        rcases List.mem_cons.mp h with x | x
        · exact absurd x.symm e
        · exact x
      obtain ⟨w, hw⟩ := indexOf_at tail
      exact ⟨w, by simp [Modules.indexOf, e, hw]⟩

/-! ## The binders among a declaration's locals -/

/-- Only the generic list declares type and const parameters. -/
theorem generic_local {d : DeclView} {x : Modules.LocalName} (mem : x ∈ d.localDecls)
    (sort : x.sort = .typeParam ∨ x.sort = .constParam) :
    x ∈ d.header.generics.flatMap (headerLocals d.site) := by
  obtain ⟨name, dom, k, pos, fld, site⟩ := x
  simp only [Modules.DeclView.localDecls, List.mem_append] at mem
  rcases mem with (((((gens | sigs) | ps) | rs) | defs) | body)
  · exact gens
  all_goals
    exfalso
    rcases sort with s | s <;> (change k = _ at s; subst s)
  · obtain ⟨⟨_, g⟩, _, h⟩ := List.mem_flatMap.mp sigs
    dsimp only at h
    cases sig : g.fnSig <;> simp [sig] at h
  · obtain ⟨⟨_, g⟩, _, h⟩ := List.mem_flatMap.mp sigs
    dsimp only at h
    cases sig : g.fnSig <;> simp [sig] at h
  · simp at ps
  · simp at ps
  · simp at rs
  · simp at rs
  · simp at defs
  · simp at defs
  · obtain ⟨⟨_, stmt⟩, _, h⟩ := List.mem_flatMap.mp body
    dsimp only at h
    generalize stmt.kind = k at h
    cases k <;> simp at h
    case loop label _ => cases label <;> simp at h
    case forLoop label _ _ _ _ => cases label <;> simp at h
    case matchS =>
      obtain ⟨arm, _, h⟩ := h
      cases eq : arm.head <;> simp [eq] at h
  · obtain ⟨⟨_, stmt⟩, _, h⟩ := List.mem_flatMap.mp body
    dsimp only at h
    generalize stmt.kind = k at h
    cases k <;> simp at h
    case loop label _ => cases label <;> simp at h
    case forLoop label _ _ _ _ => cases label <;> simp at h
    case matchS =>
      obtain ⟨arm, _, h⟩ := h
      cases eq : arm.head <;> simp [eq] at h

private def tagSort (v : Bool) : Modules.LocalSort := if v then .typeParam else .constParam
private def tagDomain (v : Bool) : Modules.Domain := if v then .typeName else .value

/-- A header's binders of a tag are its local declarations of that sort. -/
theorem tag_local (site : Modules.Site) (g : Generic) (n : String) (v : Bool) (dom : Modules.Domain) :
    headerLocal site n dom (tagSort v) ∈ headerLocals site g ↔
      (n, some v) ∈ headerTag g ∧ dom = tagDomain v := by
  unfold headerLocals headerTag headerLocal
  by_cases hi : (g.kind == "interface") = true
  · simp only [hi, ↓reduceIte, List.mem_map]
    constructor
    · rintro ⟨b, hb, e⟩
      cases t : Modules.isTypeId b <;> cases v <;>
        simp [Modules.groupBinder, t, tagSort] at e <;>
        exact ⟨⟨b, hb, by simp [e.1, t]⟩, by simp [tagDomain, ← e.2]⟩
    · rintro ⟨⟨b, hb, e⟩, rfl⟩
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, t⟩ := e
      refine ⟨b, hb, ?_⟩
      cases v <;> simp [Modules.groupBinder, t, tagSort, tagDomain]
  · by_cases hc : (g.kind == "const") = true
    · have k : g.kind = "const" := eq_of_beq hc
      cases v <;> simp [k, tagSort, tagDomain]
    · by_cases hf : (g.kind == "fn") = true
      · have k : g.kind = "fn" := eq_of_beq hf
        cases v <;> simp [k, tagSort]
      · cases v <;> simp [hi, hc, hf, tagSort, tagDomain]

/-- What a header's binder is among TYPE-6's locals. -/
structure Binder (l : LocalDecl) (n : String) (v : Bool) : Prop where
  name : l.name = n
  cls : l.cls = if v then .genericType else .constGeneric
  sort : l.sort ≠ .result
  covers : ∀ stmts pt, l.region.covers stmts pt = true

theorem binder_of_local {d : DeclView} {l : LocalDecl} (mem : l ∈ localsOf d)
    (cls : l.cls = .genericType ∨ l.cls = .constGeneric) :
    ∃ v, (l.name, some v) ∈ headerTags d.header.generics ∧ Binder l l.name v := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  have clsEq : (Modules.LocalName.decl x).cls = localClass x.sort := by
    cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  have nameEq : (Modules.LocalName.decl x).name = x.name := by
    cases hp : x.pos <;> simp [Modules.LocalName.decl, hp]
  rw [clsEq] at cls
  have sort : x.sort = .typeParam ∨ x.sort = .constParam := by
    revert cls
    cases x.sort <;> decide
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp (generic_local hx sort)
  have form : ∃ n dom s, x = headerLocal d.site n dom s := by
    unfold headerLocals at h
    repeat' split at h
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact ⟨_, _, _, rfl⟩
    all_goals exact ⟨_, _, _, List.mem_singleton.mp h⟩
  obtain ⟨n, dom, s, rfl⟩ := form
  have read (v : Bool) (e : s = tagSort v) :
      ∃ v, ((Modules.LocalName.decl (headerLocal d.site n dom s)).name, some v) ∈ headerTags d.header.generics ∧
        Binder (Modules.LocalName.decl (headerLocal d.site n dom s))
          (Modules.LocalName.decl (headerLocal d.site n dom s)).name v := by
    subst e
    refine ⟨v, List.mem_flatMap.mpr ⟨g, hg, ?_⟩, ?_⟩
    · rw [nameEq]
      exact ((tag_local d.site g n v dom).mp h).1
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [clsEq]
        cases v <;> rfl
      · cases v <;> (intro e; cases e)
      · intro stmts pt
        cases v <;> cases pt <;> rfl
  rcases sort with e | e
  · exact read true e
  · exact read false e

theorem local_of_tag {d : DeclView} {n : String} {v : Bool}
    (h : (n, some v) ∈ headerTags d.header.generics) : ∃ l ∈ localsOf d, Binder l n v := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  have mem := (tag_local d.site g n v (tagDomain v)).mpr ⟨h, rfl⟩
  obtain ⟨rest, all⟩ := localDecls_prefix d
  refine ⟨Modules.LocalName.decl (headerLocal d.site n (tagDomain v) (tagSort v)), ?_, ?_⟩
  · unfold localsOf
    rw [all]
    exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, mem⟩), rfl⟩
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · cases v <;> rfl
    · cases v <;> (intro e; cases e)
    · intro stmts pt
      cases v <;> cases pt <;> rfl

/-- The local names MOD-4 reads hold the binders of every header (O5562). -/
theorem binder_recordLocal {r : Modules.RecordView} {d : DeclView} (mem : d ∈ r.decls) {n : String} {v : Bool}
    (h : (n, some v) ∈ headerTags d.header.generics) : (n, tagDomain v) ∈ r.locals := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  have loc := (tag_local d.site g n v (tagDomain v)).mpr ⟨h, rfl⟩
  obtain ⟨rest, all⟩ := localDecls_prefix d
  unfold Modules.RecordView.locals
  refine List.mem_flatMap.mpr ⟨d, mem, List.mem_filterMap.mpr
    ⟨headerLocal d.site n (tagDomain v) (tagSort v), ?_, ?_⟩⟩
  · rw [all]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, loc⟩)
  · cases v <;> rfl

/-! ## One declaration of an accepted module -/

/-- What the acceptance of its module gives a function declaration. -/
structure Side (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView) : Prop where
  record : f ∈ p.recordsOf m
  member : d ∈ (p.view f).decls
  listed : (f, d) ∈ moduleDecls p m
  func : d.kind = .func
  source : SourceFormat p
  inventory : type6Inventory pr l3 p m = []
  aliases : Modules.mod4 pr p m = []
  clean : ArgumentExpansion.Clean (NameScope.of pr l3 p m f d)

theorem side_of {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program} {u : Modules.BoundUnit}
    {m : ModId} {f : FileId} {d : DeclView} (pass : ModulesPass pr l3 sel p u) (unit : m ∈ p.unitModules)
    (mem : (f, d) ∈ moduleDecls p m) (func : d.kind = .func) : Side pr l3 p m f d := by
  have reports := (moduleReportSources pr l3 sel p u pass m unit).2
  exact ⟨recordOf_decl mem, decl_of_decl mem, mem, func, pass.source, reports.inventory, reports.aliases,
    ArgumentExpansion.clean (reports.declarations f d mem).arguments⟩

section OneSide

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}

theorem Side.shape (S : Side pr l3 p m f d) : SourceRecord.shape d = true := S.source.shape f d S.member

theorem Side.once (S : Side pr l3 p m f d) : Modules.InventoryOnce p m :=
  inventoryConditionsGiveOnce pr l3 p m S.inventory

theorem Side.tags (S : Side pr l3 p m f d) : ∀ e ∈ headerTags d.header.generics,
    (e.2 = none → e.1 = "") ∧ ∀ v, e.2 = some v → Modules.isTypeId e.1 = v :=
  tags_kind S.shape S.func

/-- Conditions 3 and 5 of TYPE-6 on a declaration's local name: no prelude
name and no declaration of the module competes with it. -/
theorem Side.free (S : Side pr l3 p m f d) {l : LocalDecl} (mem : l ∈ localsOf d) (sort : l.sort ≠ .result) :
    preludeConflicts pr l3 l.name [l.cls] = [] ∧
      ∀ e ∈ (Modules.inventory p m).map (·.2), e.name = l.name →
        ∀ c ∈ kindClasses e.kind, competes c l.cls false = false := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  have ok := local_faults_nil S.inventory S.listed
  have cond : localCondition pr l3 d.stmts ((Modules.inventory p m).map (·.2)) (localsOf d) k l = none := by
    have := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp ok).2 (k, l) (indexed_iff.mpr hk)
    simpa using this
  have sort' : (l.sort == .result) = false := by simpa using sort
  unfold localCondition at cond
  try dsimp only at cond
  split at cond
  · contradiction
  split at cond
  · contradiction
  simp only [sort', Bool.false_eq_true, ↓reduceIte] at cond
  split at cond
  · contradiction
  rename_i none3
  split at cond
  · contradiction
  split at cond
  · contradiction
  rename_i none5
  refine ⟨none3, fun e he name c hc => ?_⟩
  unfold shadowed at none5
  have flat := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp none5).2 e
    (List.mem_filter.mpr ⟨he, by simpa using name⟩)
  have empty := List.map_eq_nil_iff.mp flat
  have := List.filter_eq_nil_iff.mp empty c hc
  simpa using this

theorem preludeConflicts_nil {name : String} {cs : List DeclClass} (h : preludeConflicts pr l3 name cs = []) :
    ∀ c ∈ cs, ∀ q ∈ prelClasses pr l3 name, competes c q false = false := by
  intro c hc q hq
  cases comp : competes c q false
  · rfl
  · exfalso
    unfold preludeConflicts at h
    have mem : (q, s!"prelude::{name}") ∈ (cs.flatMap fun c =>
        ((prelClasses pr l3 name).filter fun q => competes c q false).map fun q => (q, s!"prelude::{name}")) :=
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, comp⟩, rfl⟩⟩
    have sorted := (List.mem_mergeSort (le := fun a b => decide (a.1.domain.rank ≤ b.1.domain.rank))).mpr mem
    dsimp only at h
    rw [h] at sorted
    cases sorted

/-- No visible declaration of the module's nominal domain takes the spelling
of a header's type binder: TYPE-6 condition 5. -/
theorem Side.binder_inventory (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics)
    {e : DeclView} (vis : e ∈ Modules.visibleDecls p m f) (name : e.name = n) : e.kind.domain ≠ .typeName := by
  intro dom
  obtain ⟨l, hl, b⟩ := local_of_tag ((typeBinders_tag S.shape S.func).mp hn)
  obtain ⟨g, inv⟩ := visible_inventory S.record vis
  have none := (S.free hl b.sort).2 e (List.mem_map.mpr ⟨_, inv, rfl⟩) (name.trans b.name.symm)
  rw [b.cls] at none
  revert none dom
  cases e.kind <;> decide

/-- PRE-1's nominal types do not take it either: TYPE-6 condition 3. -/
theorem Side.binder_prelude (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics) :
    DeclClass.nominalType ∉ prelClasses pr l3 n := by
  intro mem
  obtain ⟨l, hl, b⟩ := local_of_tag ((typeBinders_tag S.shape S.func).mp hn)
  have none := preludeConflicts_nil (S.free hl b.sort).1 l.cls List.mem_cons_self .nominalType
    (by rw [b.name]; exact mem)
  rw [b.cls] at none
  exact absurd none (by decide)

theorem aliasHome_module {a : Modules.AliasView} {n : ModId}
    (h : Modules.aliasHome p m a = some (n, .module)) : a.upper = false := by
  cases hu : a.upper
  · rfl
  · exfalso
    unfold Modules.aliasHome at h
    cases hr : p.recordRoot m a.path.root with
    | none => simp [hr] at h
    | some r =>
      simp only [hr, hu, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_some, pure, guard] at h
      repeat' split at h
      all_goals simp_all

/-- An uppercase alias binds a name of the type domain [MOD-4]. -/
theorem aliasTarget_upper {a : Modules.AliasView} {t : Target} (up : a.upper = true)
    (h : Modules.aliasTarget p m f a = .target t) : t.domains = [.typeName] := by
  simp only [Modules.aliasTarget] at h
  split at h
  · split at h <;> cases h
  · rename_i n slot home
    split at h
    · cases h
    split at h
    · exact absurd (aliasHome_module home) (by rw [up]; decide)
    · simp only [up, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i e found
        cases h
        obtain ⟨dom, hd, hit⟩ := aliasDecl_lookup found
        obtain rfl := List.mem_singleton.mp hd
        simp [Target.domains, lookupIn_domain hit]
      · cases h
    · split at h
      · split at h
        · cases h
        · split at h <;> cases h
          rfl
      · cases h

theorem Side.alias_clean (S : Side pr l3 p m f d) {a : Modules.AliasView} (mem : a ∈ (p.view f).aliases)
    {t : Target} (h : Modules.aliasTarget p m f a = .target t) :
    ∃ earlier, Modules.aliasCollision pr p m f earlier a t = none := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have each := List.flatMap_eq_nil_iff.mp S.aliases f S.record
  have one := List.filterMap_eq_nil_iff.mp each (i, a) (indexed_iff.mpr hi)
  simp only [h, Option.map_eq_none_iff] at one
  exact ⟨_, one⟩

/-- No alias of the record that binds a target takes the spelling of a
header's type binder: MOD-4's collision with a local declaration. -/
theorem Side.binder_alias (S : Side pr l3 p m f d) {n : String} (hn : n ∈ typeBinders d.header.generics)
    {a : Modules.AliasView} (mem : a ∈ (p.view f).aliases) (name : a.name = n) (t : Target) :
    Modules.aliasTarget p m f a ≠ .target t := by
  intro h
  have tag := (typeBinders_tag S.shape S.func).mp hn
  have up : a.upper = true := by
    have cls := S.source.aliases f a mem
    have ty : Modules.isTypeId n = true := (S.tags _ tag).2 true rfl
    unfold SourceRecord.aliasClass at cls
    rw [name, ty] at cls
    simpa using cls
  have doms := aliasTarget_upper up h
  obtain ⟨earlier, clean⟩ := S.alias_clean mem h
  have loc : ((p.view f).locals.any fun x => x.1 == a.name && t.domains.contains x.2) = true := by
    refine List.any_eq_true.mpr ⟨(n, .typeName), binder_recordLocal S.member tag, ?_⟩
    rw [doms, name]
    simp
    try rfl
  unfold Modules.aliasCollision at clean
  dsimp only at clean
  split at clean
  · cases clean
  split at clean
  · cases clean
  split at clean
  · cases clean
  rename_i none
  simp only at loc
  rw [if_pos loc] at clean
  cases clean

end OneSide

end L3
end Kernel
