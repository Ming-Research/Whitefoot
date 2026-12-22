import Whitefoot.TypeProof.ModuleInputCompose
import Whitefoot.TypeProof.Constants
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.SelectedNames
import Whitefoot.BindingKeys

/-! # The value of a const argument's name (L3, #1551)

A const argument's name that finds a program const of an integer type reads
the value `namedConstInt` gives it: the reader follows the const's IDENT
`cvalue`s along their lookups and evaluates each step with CONST-2's own
`evalCV`. In an accepted program CONST-2's evaluation of each module, with the
consts of the modules its lookups name taken from their interfaces, gives each
const of the module a value, and each such value at an integer type is the
reader's value of the const it names. A chain of the reader enters a
declaration of a module split at most once before it reaches a literal, so the
module splits of the records' declarations bound its length. -/

namespace Kernel
namespace L3.ConstNames

open Modules (Params ModId FileId DeclView DeclRef CVTok TyW WTok Site)
open SourceRecord

/-! ## The reader's steps -/

section Reader

variable {sc : NameScope}

private theorem some_of_toOption {α β : Type} {e : Except α β} {v : β} (h : e.toOption = some v) :
    e = .ok v := by
  cases e <;> simp_all [Except.toOption]

private theorem kind_beq {d : DeclView} (h : d.kind = .constDecl) : (d.kind == .constDecl) = true := by
  rw [h]; rfl

private theorem kind_of_beq {d : DeclView} (h : (d.kind == .constDecl) = true) : d.kind = .constDecl := by
  cases e : d.kind <;> rw [e] at h <;> first | rfl | contradiction

private theorem written_int {w : TyW} {t : Ty} (h : writtenIntTy w = some t) : ∃ b s, t = .int b s := by
  unfold writtenIntTy at h
  split at h
  · obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp h
    cases u <;> simp at hu
    subst hu
    exact ⟨_, _, rfl⟩
  · cases h

private theorem int_beq {t : Ty} {b : Nat} {s : Bool} (h : (t == Ty.int b s) = true) : t = .int b s :=
  ConstTyping.sameType _ _ h

private theorem int_parts (inv : Inventory) (b : Nat) (s : Bool) :
    (rowOf inv (.int b s)).parts = .noStep := by
  unfold rowOf; split <;> first | contradiction | rfl

private theorem int_measures (inv : Inventory) (b : Nat) (s : Bool) :
    (rowOf inv (.int b s)).measures = [.noMeasure] := by
  unfold rowOf; split <;> first | contradiction | rfl

/-- An IDENT's step of `evalCV`: an entry of its spelling whose type is the
type it is judged at. -/
private theorem ident_eval {inv : Inventory} {env : ConstEnv} {x : String} {t : Ty} {w : Owned}
    (h : evalCV inv env (.ident x) t = .ok w) :
    ∃ e ∈ env, e.1 = x ∧ (e.2.1 == t) = true ∧ e.2.2 = w := by
  simp only [evalCV] at h
  split at h
  · rename_i y t' v hf
    have hy := List.find?_some hf
    split at h
    · rename_i hc
      have hvw : v = w := Except.ok.inj h
      exact ⟨(y, t', v), List.mem_of_find?_eq_some hf, eq_of_beq hy,
        (Bool.and_eq_true_iff.mp hc).2, hvw⟩
    · contradiction
  · contradiction

private theorem ident_int {inv : Inventory} {x : String} {b : Nat} {s : Bool} {w : Owned} :
    evalCV inv [(x, .int b s, w)] (.ident x) (.int b s) = .ok w := by
  have parts : ((rowOf inv (.int b s)).parts == .noStep) = true := by
    simp [int_parts]
  have same : (Ty.int b s == Ty.int b s) = true := by
    change (Ty.int b s).beq (Ty.int b s) = true
    simp [Ty.beq]
  have found : [(x, Ty.int b s, w)].find? (·.1 == x) = some (x, .int b s, w) := by simp
  rw [evalCV, found]
  simp [parts, same]

/-- A `cvalue` that defines a value of an integer type is a literal or an
IDENT. -/
private theorem int_shape {inv : Inventory} {env : ConstEnv} {cv : CValue} {b : Nat} {s : Bool}
    {v : Owned} (h : evalCV inv env cv (.int b s) = .ok v) :
    (∃ i t, cv = .num i t) ∨ ∃ y, cv = .ident y := by
  cases cv with
  | num i t => exact .inl ⟨i, t, rfl⟩
  | ident y => exact .inr ⟨y, rfl⟩
  | floatLit _ _ => first | (simp [evalCV] at h; done) | (rw [evalCV] at h; contradiction)
  | unitLit => first | (simp [evalCV] at h; done) | (rw [evalCV] at h; contradiction)
  | unresolved _ _ => first | (simp [evalCV] at h; done) | (rw [evalCV] at h; contradiction)
  | str _ =>
    exfalso
    first
      | (simp [evalCV, int_measures] at h; done)
      | (rw [evalCV, int_measures] at h; split at h <;> first | contradiction | simp_all)
  | list _ =>
    exfalso
    first
      | (simp [evalCV, int_measures] at h; done)
      | (rw [evalCV, int_measures] at h; split at h <;> first | contradiction | simp_all)
  | construct _ _ _ _ =>
    exfalso
    simp only [evalCV] at h
    split at h
    · contradiction
    · split at h <;> first | contradiction | simp_all

/-- One step of the reader: a literal, or an IDENT whose lookup finds a const
the reader gives a value at a smaller fuel. -/
private theorem value_succ {F : Nat} {r : DeclRef} {d : DeclView} {v : Owned}
    (h : namedConstValue sc (F + 1) r d = some v) :
    ∃ t dsc, d.kind = .constDecl ∧ writtenIntTy d.constTy = some t ∧ scopeOf sc r d = some dsc ∧
      ((∃ n suffix, d.cvalue = [.num n suffix] ∧ evalCV ⟨[]⟩ [] (cvalueNum n suffix) t = .ok v) ∨
       ∃ x r' d' cls t' v', d.cvalue = [.ident x] ∧
         lookup dsc (cvalueIdentUse x d.site) = .ok (.target (.decl r' d') cls) ∧
         writtenIntTy d'.constTy = some t' ∧ namedConstValue sc F r' d' = some v' ∧
         evalCV ⟨[]⟩ [(x, t', v')] (.ident x) t = .ok v) := by
  simp only [namedConstValue] at h
  split at h
  · rename_i t dsc hk ht hs
    refine ⟨t, dsc, kind_of_beq hk, ht, hs, ?_⟩
    split at h
    · rename_i n suffix hc
      exact .inl ⟨n, suffix, hc, some_of_toOption h⟩
    · rename_i x hc
      split at h
      · rename_i r' d' cls hl
        obtain ⟨t', ht', rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v', hv', last⟩ := Option.bind_eq_some_iff.mp rest
        exact .inr ⟨x, r', d', cls, t', v', hc, hl, ht', hv', some_of_toOption last⟩
      · contradiction
    · contradiction
  · contradiction

private theorem value_num {F : Nat} {r : DeclRef} {d : DeclView} {t : Ty} {dsc : NameScope}
    {n : Int} {suffix : String} {v : Owned}
    (hk : d.kind = .constDecl) (ht : writtenIntTy d.constTy = some t) (hs : scopeOf sc r d = some dsc)
    (hc : d.cvalue = [.num n suffix]) (he : evalCV ⟨[]⟩ [] (cvalueNum n suffix) t = .ok v) :
    namedConstValue sc (F + 1) r d = some v := by
  simp [namedConstValue, kind_beq hk, ht, hs, hc, he, Except.toOption]

private theorem value_ident {F : Nat} {r r' : DeclRef} {d d' : DeclView} {t t' : Ty}
    {dsc : NameScope} {x : String} {cls : DeclClass} {v' v : Owned}
    (hk : d.kind = .constDecl) (ht : writtenIntTy d.constTy = some t) (hs : scopeOf sc r d = some dsc)
    (hc : d.cvalue = [.ident x])
    (hl : lookup dsc (cvalueIdentUse x d.site) = .ok (.target (.decl r' d') cls))
    (ht' : writtenIntTy d'.constTy = some t') (hv : namedConstValue sc F r' d' = some v')
    (he : evalCV ⟨[]⟩ [(x, t', v')] (.ident x) t = .ok v) :
    namedConstValue sc (F + 1) r d = some v := by
  simp [namedConstValue, kind_beq hk, ht, hs, hc, hl, ht', hv, he, Except.toOption]

/-- The reader's values are integers. -/
theorem value_int {F : Nat} {r : DeclRef} {d : DeclView} {v : Owned}
    (h : namedConstValue sc F r d = some v) : ∃ b s n, v = .int b s n := by
  induction F generalizing r d v with
  | zero => simp [namedConstValue] at h
  | succ F ih =>
    obtain ⟨t, _, _, ht, _, alts⟩ := value_succ h
    obtain ⟨b, s, rfl⟩ := written_int ht
    rcases alts with ⟨n, suffix, _, he⟩ | ⟨x, _, _, _, t', v', _, _, _, hv, he⟩
    · simp only [cvalueNum, evalCV] at he
      split at he
      · cases he; exact ⟨_, _, _, rfl⟩
      · contradiction
    · obtain ⟨e, he1, _, _, hw⟩ := ident_eval he
      rw [List.mem_singleton] at he1
      subst he1
      subst hw
      exact ih hv

private theorem value_mono {F : Nat} {r : DeclRef} {d : DeclView} {v : Owned}
    (h : namedConstValue sc F r d = some v) : namedConstValue sc (F + 1) r d = some v := by
  induction F generalizing r d v with
  | zero => simp [namedConstValue] at h
  | succ F ih =>
    obtain ⟨t, dsc, hk, ht, hs, alts⟩ := value_succ h
    rcases alts with ⟨n, suffix, hc, he⟩ | ⟨x, r', d', cls, t', v', hc, hl, ht', hv, he⟩
    · exact value_num hk ht hs hc he
    · exact value_ident hk ht hs hc hl ht' (ih hv) he

private theorem value_le {F G : Nat} {r : DeclRef} {d : DeclView} {v : Owned}
    (h : namedConstValue sc F r d = some v) (le : F ≤ G) : namedConstValue sc G r d = some v := by
  induction le with
  | refl => exact h
  | step _ ih => exact value_mono ih

/-! ## The reader's chain repeats no declaration -/

private theorem nodup_suffix {α : Type} : ∀ (A : List α) {B : List α}, (A ++ B).Nodup → B.Nodup
  | [], _, h => h
  | _ :: A, _, h => nodup_suffix A (List.nodup_cons.mp h).2

/-- A list of distinct entries of another list is no longer than it. -/
private theorem nodup_length {α : Type} [DecidableEq α] :
    ∀ {l m : List α}, l.Nodup → (∀ a ∈ l, a ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, nd, sub => by
    obtain ⟨notin, rest⟩ := List.nodup_cons.mp nd
    have am : a ∈ m := sub a List.mem_cons_self
    have sub' : ∀ b ∈ l, b ∈ m.erase a := fun b hb =>
      (List.mem_erase_of_ne (fun (e : b = a) => notin (e ▸ hb))).mpr (sub b (List.mem_cons_of_mem _ hb))
    have ih := nodup_length rest sub'
    rw [List.length_erase_of_mem am] at ih
    have pos : 0 < m.length := by
      cases m with
      | nil => simp at am
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

/-- The declarations a reader's chain enters, from the first to the literal
at its end. -/
private inductive Chain (sc : NameScope) : List BindingKey → Prop where
  | last (k : BindingKey) (v : Owned) : namedConstValue sc 1 k.ref k.decl = some v → Chain sc [k]
  | link (k k' : BindingKey) (rest : List BindingKey) : Chain sc (k' :: rest) →
      (∀ F w, namedConstValue sc F k'.ref k'.decl = some w →
        ∃ u, namedConstValue sc (F + 1) k.ref k.decl = some u) →
      Chain sc (k :: k' :: rest)

private theorem chain_value {M : List BindingKey} (h : Chain sc M) :
    ∀ k L, M = k :: L → ∃ v, namedConstValue sc (L.length + 1) k.ref k.decl = some v := by
  induction h with
  | last k0 v hv => intro k L eq; cases eq; exact ⟨v, hv⟩
  | link k0 k' rest _ hn ih =>
    intro k L eq
    cases eq
    obtain ⟨w, hw⟩ := ih k' rest rfl
    exact hn _ w hw

private theorem chain_suffix {M : List BindingKey} (h : Chain sc M) :
    ∀ A k B, M = A ++ k :: B → Chain sc (k :: B) := by
  induction h with
  | last k0 v hv =>
    intro A k B eq
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .last _ v hv
    | cons a A => simp at eq
  | link k0 k' rest hc hn ih =>
    intro A k B eq
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .link _ _ _ hc hn
    | cons a A =>
      simp only [List.cons_append, List.cons.injEq] at eq
      exact ih A k B eq.2

/-- A value of the reader has a chain of distinct declarations, each of a
module split of the program's records. -/
private theorem value_path {F : Nat} {r : DeclRef} {d : DeclView} {v : Owned}
    (h : namedConstValue sc F r d = some v) :
    ∃ L, Chain sc (⟨r, d⟩ :: L) ∧ (BindingKey.mk r d :: L).Nodup ∧
      ∀ k ∈ BindingKey.mk r d :: L, k ∈ FullArguments.bindingKeys sc.p := by
  induction F generalizing r d v with
  | zero => simp [namedConstValue] at h
  | succ F ih =>
    obtain ⟨t, dsc, hk, ht, hs, alts⟩ := value_succ h
    have here : BindingKey.mk r d ∈ FullArguments.bindingKeys sc.p := FullArguments.bindingKeys_mem hs
    rcases alts with ⟨n, suffix, hc, he⟩ | ⟨x, r', d', cls, t', v', hc, hl, ht', hv, he⟩
    · refine ⟨[], .last _ v (value_num (F := 0) hk ht hs hc he),
        List.nodup_cons.mpr ⟨by simp, List.Pairwise.nil⟩, ?_⟩
      intro k hk'
      rw [List.mem_singleton.mp hk']
      exact here
    · obtain ⟨L, chain, nodup, keys⟩ := ih hv
      by_cases seen : BindingKey.mk r d ∈ BindingKey.mk r' d' :: L
      · obtain ⟨A, B, hsplit⟩ := List.append_of_mem seen
        refine ⟨B, chain_suffix chain A _ B hsplit, ?_, ?_⟩
        · rw [hsplit] at nodup
          exact nodup_suffix A nodup
        · intro k hk'
          exact keys k (by rw [hsplit]; exact List.mem_append_right _ hk')
      · refine ⟨BindingKey.mk r' d' :: L, .link _ _ _ chain ?_, List.nodup_cons.mpr ⟨seen, nodup⟩, ?_⟩
        · intro G w hw
          obtain ⟨b, s, rfl⟩ := written_int ht
          obtain ⟨e, he1, _, hty, _⟩ := ident_eval he
          rw [List.mem_singleton] at he1
          subst he1
          have same : t' = .int b s := int_beq hty
          subst same
          exact ⟨w, value_ident hk ht hs hc hl ht' hw ident_int⟩
        · intro k hk'
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact here
          · exact keys k hk'

/-- Whatever fuel gives the reader a value, the fuel `namedConstInt` gives it
gives the same value. -/
private theorem value_bound {F : Nat} {r : DeclRef} {d : DeclView} {v : Owned}
    (h : namedConstValue sc F r d = some v) :
    namedConstValue sc (FullArguments.bound sc.p + 1) r d = some v := by
  obtain ⟨L, chain, nodup, keys⟩ := value_path h
  obtain ⟨w, hw⟩ := chain_value chain _ _ rfl
  have len : (BindingKey.mk r d :: L).length ≤ (FullArguments.bindingKeys sc.p).length :=
    nodup_length nodup keys
  rw [FullArguments.bindingKeys_length] at len
  have fits : L.length + 1 ≤ FullArguments.bound sc.p + 1 := by
    simp only [List.length_cons] at len; omega
  have hw' : namedConstValue sc (FullArguments.bound sc.p + 1) r d = some w := value_le hw fits
  have hv := value_le h (Nat.le_max_left F (FullArguments.bound sc.p + 1))
  have hw'' := value_le hw' (Nat.le_max_right F (FullArguments.bound sc.p + 1))
  have same := hv.symm.trans hw''
  cases same
  exact hw'

end Reader

/-! ## Elaboration, lookup and scope of a const -/

/-- A type that elaborates to an integer type is written as its keyword. -/
private theorem elab_int {sc : NameScope} {w : TyW} {b : Nat} {s : Bool}
    (tokens : typeTokens w = true) (h : elabTy! sc none w = .int b s) :
    writtenIntTy w = some (.int b s) := by
  unfold elabTy! at h
  split at h
  · rename_i ty ok
    subst h
    cases w with
    | nil => simp [typeTokens] at tokens
    | cons tok ts =>
      cases tok with
      | prim kw =>
        cases ts with
        | cons _ _ => simp [typeTokens] at tokens
        | nil =>
          cases hp : primTy kw with
          | none => simp [typeTokens, hp] at tokens
          | some u =>
            have good : shapeTy sc none default [.prim kw] = .ok u := by
              first
                | (simp only [shapeTy, shapeArgs, List.length_cons, List.length_nil, shapeItems, hp]; done)
                | (simp only [shapeTy, shapeArgs, List.length_cons, List.length_nil, shapeItems, hp]; rfl)
                | (simp [shapeTy, shapeArgs, shapeItems, hp]; done)
                | (simp [shapeTy, shapeArgs, shapeItems, hp]; rfl)
            have same := (elab_atom (by intros; simp) (by intros; simp)).mp ok
            rw [good] at same
            cases same
            simp [writtenIntTy, hp]
      | name q k =>
        obtain ⟨found, args, _, head⟩ := elabTy_name ok
        have eq := Except.ok.inj
          (head.symm.trans ((elab_atom (by intros; simp) (by intros; simp)).mp ok))
        simp only [namedTy] at eq
        split at eq <;> first | cases eq | simp at eq
      | _ => first | (simp [typeTokens] at tokens; done) | cases tokens
  · cases h

private theorem const_shape {d : DeclView} (h : shape d = true) (kind : d.kind = .constDecl) :
    constName d.name = true ∧ typeTokens d.constTy = true ∧ values 1 d.cvalue = true := by
  simp only [shape, Bool.and_eq_true, and_assoc] at h
  have part := h.2.2.2.2.1
  rw [ite_eq_left (kind_beq kind)] at part
  simpa only [Bool.and_eq_true, and_assoc] using part

private theorem single_num {i : Int} {suffix : String} {rest : List CVTok}
    (h : values 1 (.num i suffix :: rest) = true) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons _ _ => simp [values] at h

private theorem single_ident {x : String} {rest : List CVTok}
    (h : values 1 (.ident x :: rest) = true) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons _ _ => simp [values] at h

/-- What CONST-2 reads of a `cvalue` that defines a value of an integer type:
a literal or an IDENT, its first token. -/
private theorem int_cvalue {sc : NameScope} {tok : CVTok} {rest : List CVTok} {fuel : Nat}
    {v0 : CValue} {rest' : List CVTok} {spell : String → String}
    {inv : Inventory} {env : ConstEnv} {b : Nat} {s : Bool} {v : Owned}
    (read : cvalueOf sc (tok :: rest) (fuel + 1) = some (v0, rest'))
    (ok : evalCV inv env (v0.renameIdents spell) (.int b s) = .ok v) :
    (∃ i suffix, tok = .num i suffix ∧ v0 = cvalueNum i suffix) ∨
      ∃ x, tok = .ident x ∧ v0 = .ident x := by
  cases tok with
  | num i suffix =>
    simp only [cvalueOf, Option.some.injEq, Prod.mk.injEq] at read
    exact .inl ⟨i, suffix, rfl, read.1.symm⟩
  | ident x =>
    simp only [cvalueOf, Option.some.injEq, Prod.mk.injEq] at read
    exact .inr ⟨x, rfl, read.1.symm⟩
  | float _ _ =>
    simp only [cvalueOf, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, _⟩ := read
    rcases int_shape ok with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [CValue.renameIdents] at h
  | unitLit =>
    simp only [cvalueOf, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, _⟩ := read
    rcases int_shape ok with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [CValue.renameIdents] at h
  | str _ =>
    simp only [cvalueOf, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, _⟩ := read
    rcases int_shape ok with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [CValue.renameIdents] at h
  | list _ =>
    simp only [cvalueOf] at read
    obtain ⟨⟨vs, r⟩, _, eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    rcases int_shape ok with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [CValue.renameIdents] at h
  | construct _ _ _ _ =>
    simp only [cvalueOf] at read
    obtain ⟨⟨vs, r⟩, _, eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    unfold initializerConstruction at ok
    split at ok <;> rcases int_shape ok with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [CValue.renameIdents] at h

private theorem decl_listed {p : Modules.Program} {m : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ moduleDecls p m) : f ∈ p.recordsOf m ∧ d ∈ (p.view f).decls := by
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hm
  cases eq
  exact ⟨hg, he⟩

private theorem unlisted {p : Modules.Program} {n : ModId} {f : FileId} {d : DeclView}
    (h : (f, d) ∈ Modules.inventory p n) : f ∈ p.recordsOf n ∧ d ∈ (p.view f).decls := by
  unfold Modules.inventory at h
  exact decl_listed (List.mem_filter.mp h).1

private theorem inventory_of {p : Modules.Program} {n : ModId} {f : FileId} {d : DeclView}
    (hf : f ∈ p.recordsOf n) (hd : d ∈ (p.view f).decls) (kind : d.kind = .constDecl) :
    (f, d) ∈ Modules.inventory p n :=
  Resolution.inventory_mem (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨d, hd, rfl⟩⟩)
    (by rw [kind]; intro h; cases h)

/-- A declaration a reference names is declared in a record of the
reference's module: an interface it names from another module is that
module's interface record. -/
private theorem located_record {p : Modules.Program} {m : ModId} {f : FileId} {r : DeclRef} {a : DeclView}
    (src : SourceFormat p) (hf : f ∈ p.recordsOf m) (loc : Resolution.Located p m f r a) :
    ∃ n f, r = .decl n a.name ∧ f ∈ p.recordsOf n ∧ a ∈ (p.view f).decls := by
  obtain ⟨n, rfl, loc⟩ := loc
  rcases loc with ⟨rfl, seen⟩ | ⟨reg, _, _, mem⟩
  · obtain ⟨g, hg, ha⟩ := Resolution.visible_record hf seen
    exact ⟨_, g, rfl, hg, ha⟩
  · have file := src.interfaces n
    have nonempty : (p.view n.interfaceFile).decls.isEmpty = false := by
      cases e : (p.view n.interfaceFile).decls with
      | nil => rw [e] at mem; contradiction
      | cons => rfl
    exact ⟨n, n.interfaceFile, rfl, by simpa [interfaceRecorded, reg, nonempty] using file, mem⟩

private theorem unit_eq {p : Modules.Program} {u : Modules.BoundUnit} (h : Modules.boundUnit p = .ok u) :
    p.unitModules = u.modules := by
  unfold Modules.Program.unitModules; rw [h]

/-- The one const of a spelling in a module whose inventory declares each
spelling once in a domain is the record it is declared in. -/
private theorem source_of {p : Modules.Program} {n : ModId} {f : FileId} {d : DeclView}
    (once : Modules.InventoryOnce p n) (mem : (f, d) ∈ Modules.inventory p n)
    (kind : d.kind = .constDecl) : declSource p (.decl n d.name) d = some (n, f) := by
  obtain ⟨hf, hd⟩ := unlisted mem
  simp only [declSource]
  cases he : (p.recordsOf n).find? (fun g => (p.view g).decls.any fun b => b.name == d.name && decide (b = d)) with
  | none =>
    have yes : (p.view f).decls.any (fun b => b.name == d.name && decide (b = d)) = true :=
      List.any_eq_true.mpr ⟨d, hd, by simp⟩
    exact absurd yes (List.find?_eq_none.mp he f hf)
  | some g =>
    have hg := List.mem_of_find?_eq_some he
    have found := List.find?_some he
    have hany : (p.view g).decls.any (fun b => b.name == d.name && decide (b = d)) = true := found
    obtain ⟨b, hb, test⟩ := List.any_eq_true.mp hany
    have hbd : b = d := of_decide_eq_true (Bool.and_eq_true_iff.mp test).2
    rw [hbd] at hb
    have same : g = f := (Prod.mk.inj (once (g, d) (inventory_of hg hb kind) (f, d) mem rfl rfl)).1
    subst same
    rfl

private theorem scope_of {sc : NameScope} {n : ModId} {f : FileId} {d : DeclView}
    (once : Modules.InventoryOnce sc.p n) (mem : (f, d) ∈ Modules.inventory sc.p n)
    (kind : d.kind = .constDecl) :
    scopeOf sc (.decl n d.name) d = some (NameScope.of sc.pr sc.l3 sc.p n f d) := by
  simp only [scopeOf, source_of once mem kind, Option.map_some]

private theorem find_one {α : Type} {P : α → Bool} {l : List α} {a : α} (mem : a ∈ l)
    (yes : P a = true) (only : ∀ b ∈ l, P b = true → b = a) : l.find? P = some a := by
  cases h : l.find? P with
  | none => exact absurd yes (List.find?_eq_none.mp h a mem)
  | some b => rw [only b (List.mem_of_find?_eq_some h) (List.find?_some h)]

/-- The scope `ctermTy` reads a const's declared type in: the record the
const is declared in. -/
private theorem constant_scope {sc : NameScope} {n : ModId} {f : FileId} {d : DeclView}
    (once : Modules.InventoryOnce sc.p n) (mem : (f, d) ∈ Modules.inventory sc.p n)
    (kind : d.kind = .constDecl) :
    constantScope sc n d.name = some (NameScope.of sc.pr sc.l3 sc.p n f d) := by
  unfold constantScope L3.inventoryScope
  rw [find_one mem]
  all_goals first
    | rfl
    | (simp [kind_beq kind]; done)
    | (rintro ⟨g, e⟩ he hp; simp only [Bool.and_eq_true] at hp;
       exact once (g, e) he (f, d) mem (eq_of_beq hp.1) (by simp only [kind_of_beq hp.2, kind]))

/-- The declared type `ctermTy` reads of a name that finds a program const. -/
private theorem cterm_of {sc : NameScope} {s : String} {pt : Point} {site : Site} {n : ModId}
    {k : String} {d' : DeclView} {src : NameScope}
    (hl : lookup sc (constNameUse s pt site) = .ok (.target (.decl (.decl n k) d') .namedConst))
    (hs : constantScope sc n k = some src) :
    ctermTy sc pt site (.name s) = some (elabTy! src none src.d.constTy) := by
  simp only [ctermTy, hl, namedConstTy, hs, Option.map_some]

private theorem from_candidates {xs acc : List Found} {x : Found}
    (h : x ∈ xs.foldl (fun (l : List Found) y =>
      if l.any (·.key == y.key) then l else l ++ [y]) acc) :
    x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl h
  | cons y ys ih =>
    rw [List.foldl_cons] at h
    rcases ih h with h | h
    · split at h
      · exact Or.inl h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem prel_value {pr : Params} {l3 : L3Params} {c : DeclClass}
    (ha : c = .namedConst ∨ c = .constGeneric) (n : String) : c ∉ prelClasses pr l3 n := by
  intro hc
  unfold prelClasses at hc
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨⟨y, k⟩, _, hx⟩ := List.mem_filterMap.mp h
    rcases ha with rfl | rfl <;> cases k <;>
      first
        | (simp at hx; done)
        | (simp only at hx; split at hx <;> simp_all)
  · obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
    have cond := (List.mem_filter.mp hx).2
    rcases ha with rfl | rfl <;> simp [eq, DeclClass.domain] at cond

private theorem class_of {pr : Params} {l3 : L3Params} {t : Modules.Target} {c : DeclClass}
    (hc : c ∈ targetClasses pr l3 t) (ha : c = .namedConst ∨ c = .constGeneric) :
    ∃ r d, t = .decl r d ∧ c = .namedConst ∧ d.kind = .constDecl := by
  cases t with
  | decl r d =>
    refine ⟨r, d, rfl, ?_⟩
    simp only [targetClasses] at hc
    revert hc
    rcases ha with rfl | rfl <;> cases d.kind <;> simp [kindClasses]
  | variant _ _ _ =>
    simp only [targetClasses, List.mem_singleton] at hc
    rcases ha with rfl | rfl <;> first | cases hc | simp at hc
  | prelude n _ => exact (prel_value ha n hc).elim
  | module _ => simp [targetClasses] at hc

/-- A lexical name written alone whose lookup admits only const classes finds
a local of an admitted class or a program const by its module-level
resolution. -/
private theorem found_const {sc : NameScope} {u : NameUse} {x : Found} {name : String}
    (single : u.path.single? = some name) (dom : u.domain = .lexical)
    (admits : ∀ c ∈ u.admits, c = .namedConst ∨ c = .constGeneric)
    (h : lookup sc u = .ok x) :
    (∃ l, x = .local l ∧ l ∈ sc.locals ∧ l.cls ∈ u.admits) ∨
      ∃ r d, x = .target (.decl r d) .namedConst ∧ d.kind = .constDecl ∧
        ∃ md, Modules.resolveName sc.pr sc.p sc.m sc.f md name = some (.decl r d) := by
  have cands := lookupUnique sc u x (by rw [dom]; intro e; cases e) (by rw [single]; rfl) h
  have mem : x ∈ sc.candidates u := by rw [cands]; exact List.mem_cons_self
  simp only [NameScope.candidates, single] at mem
  obtain ⟨hin, hadm⟩ := List.mem_filter.mp mem
  have adm : x.cls ∈ u.admits := List.contains_iff_mem.mp hadm
  rcases List.mem_append.mp hin with hl | ht
  · obtain ⟨l, hlf, rfl⟩ := List.mem_map.mp hl
    exact .inl ⟨l, rfl, (List.mem_filter.mp hlf).1, adm⟩
  · right
    rw [dom] at ht
    unfold moduleCandidates at ht
    rcases from_candidates ht with ht | ht
    · cases ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨t, htr, hm⟩ := List.mem_flatMap.mp ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      obtain ⟨md, _, hres⟩ := List.mem_filterMap.mp htr
      obtain ⟨r, d, rfl, rfl, kind⟩ := class_of (List.mem_filter.mp hc).1 (admits c adm)
      exact ⟨r, d, rfl, kind, md, hres⟩
    · simp at ht

private theorem target_const {sc : NameScope} {u : NameUse} {t : Modules.Target} {c : DeclClass}
    {name : String} (single : u.path.single? = some name) (dom : u.domain = .lexical)
    (admits : ∀ c ∈ u.admits, c = .namedConst ∨ c = .constGeneric)
    (h : lookup sc u = .ok (.target t c)) :
    ∃ r d, t = .decl r d ∧ c = .namedConst ∧ d.kind = .constDecl ∧
      ∃ md, Modules.resolveName sc.pr sc.p sc.m sc.f md name = some (.decl r d) := by
  rcases found_const single dom admits h with ⟨l, eq, _⟩ | ⟨r, d, eq, kind, md, hres⟩
  · cases eq
  · cases eq; exact ⟨r, d, rfl, rfl, kind, md, hres⟩

private theorem local_not_const {d : DeclView} {l : LocalDecl} (hl : l ∈ localsOf d)
    (hc : l.cls = .namedConst) : False := by
  obtain ⟨ln, _, rfl⟩ := List.mem_map.mp hl
  have cls : (Modules.LocalName.decl ln).cls = localClass ln.sort := by
    obtain ⟨name, dom, sort, pos, field, site⟩ := ln
    cases pos <;> rfl
  rw [cls] at hc
  revert hc
  cases ln.sort <;> decide

/-! ## The lookups of a module's const program -/

section Program

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {n : ModId}
  {decls : List (FileId × DeclView)} {other : ModId → ConstEnv}

/-- The IDENT lookups of the const declarations of `decls`, as
`constProgramWith` reads them. -/
private def foundOf (pr : Params) (l3 : L3Params) (p : Modules.Program) (n : ModId)
    (decls : List (FileId × DeclView)) : List (String × String × Except Miss Found) :=
  (decls.filter (·.2.kind == .constDecl)).flatMap fun (f, d) =>
    let sc := NameScope.of pr l3 p n f d
    (d.cvalue.filterMap fun | .ident x => some x | _ => none).map fun x =>
      (d.name, x, lookup sc (cvalueIdentUse x d.site))

private def readsOf (pr : Params) (l3 : L3Params) (p : Modules.Program) (n : ModId)
    (decls : List (FileId × DeclView)) : List ((String × String) × String) :=
  (foundOf pr l3 p n decls).filterMap fun (c, x, r) =>
    match r with
    | .ok (.target (.decl (.decl n' k) _) _) => some ((c, x), if n' == n then k else (DeclRef.decl n' k).text)
    | _ => none

private def spellOf (pr : Params) (l3 : L3Params) (p : Modules.Program) (n : ModId)
    (decls : List (FileId × DeclView)) (c x : String) : String :=
  ((readsOf pr l3 p n decls).lookup (c, x)).getD x

private def readItem (pr : Params) (l3 : L3Params) (p : Modules.Program) (n : ModId) :
    FileId × DeclView → Option ConstItem := fun (f, d) =>
  let sc := NameScope.of pr l3 p n f d
  (cvalueOf sc d.cvalue (d.cvalue.length + 1)).map fun (v, _) =>
    ({ name := d.name, ty := elabTy! sc none d.constTy, value := v } : ConstItem)

private theorem items_eq : (constProgramWith pr l3 p n decls other).items =
    ((decls.filter (·.2.kind == .constDecl)).filterMap (readItem pr l3 p n)).map fun a =>
      { a with value := a.value.renameIdents (spellOf pr l3 p n decls a.name) } := rfl

private theorem resolved_eq : (constProgramWith pr l3 p n decls other).resolved =
    (foundOf pr l3 p n decls).filterMap fun (c, x, r) =>
      match r with
      | .ok _ => some (c, spellOf pr l3 p n decls c x)
      | .error _ => none := rfl

private theorem visible_eq : (constProgramWith pr l3 p n decls other).visible =
    (foundOf pr l3 p n decls).filterMap fun (_, _, r) =>
      match r with
      | .ok (.target (.decl (.decl n' k) _) _) =>
        if n' == n then none
        else ((other n').find? (·.1 == k)).map fun (_, t, v) => ((DeclRef.decl n' k).text, t, v)
      | _ => none := rfl

private theorem found_mem {c x : String} {r : Except Miss Found}
    (h : (c, x, r) ∈ foundOf pr l3 p n decls) :
    ∃ f d, (f, d) ∈ decls ∧ d.kind = .constDecl ∧ c = d.name ∧ CVTok.ident x ∈ d.cvalue ∧
      r = lookup (NameScope.of pr l3 p n f d) (cvalueIdentUse x d.site) := by
  unfold foundOf at h
  obtain ⟨⟨f, d⟩, hfd, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨hmem, hk⟩ := List.mem_filter.mp hfd
  obtain ⟨y, hy, heq⟩ := List.mem_map.mp hx
  obtain ⟨tok, htok, hsome⟩ := List.mem_filterMap.mp hy
  cases tok with
  | ident z =>
    simp only [Option.some.injEq] at hsome
    subst hsome
    cases heq
    exact ⟨f, d, hmem, kind_of_beq hk, rfl, htok, rfl⟩
  | _ => simp at hsome

private theorem found_of {f : FileId} {d : DeclView} {x : String} (hmem : (f, d) ∈ decls)
    (kind : d.kind = .constDecl) (hx : CVTok.ident x ∈ d.cvalue) :
    (d.name, x, lookup (NameScope.of pr l3 p n f d) (cvalueIdentUse x d.site)) ∈ foundOf pr l3 p n decls := by
  unfold foundOf
  refine List.mem_flatMap.mpr ⟨(f, d), List.mem_filter.mpr ⟨hmem, kind_beq kind⟩, ?_⟩
  exact List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨.ident x, hx, rfl⟩, rfl⟩

private theorem item_mem {c : ConstItem} (h : c ∈ (constProgramWith pr l3 p n decls other).items) :
    ∃ f d v rest, (f, d) ∈ decls ∧ d.kind = .constDecl ∧
      cvalueOf (NameScope.of pr l3 p n f d) d.cvalue (d.cvalue.length + 1) = some (v, rest) ∧
      c = { name := d.name, ty := elabTy! (NameScope.of pr l3 p n f d) none d.constTy,
            value := v.renameIdents (spellOf pr l3 p n decls d.name) } := by
  rw [items_eq] at h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨f, d⟩, hfd, hread⟩ := List.mem_filterMap.mp ha
  obtain ⟨hmem, hk⟩ := List.mem_filter.mp hfd
  obtain ⟨⟨v, rest⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp hread
  exact ⟨f, d, v, rest, hmem, kind_of_beq hk, hv, rfl⟩

private theorem decl_item {f : FileId} {d : DeclView} {v : CValue} {rest : List CVTok}
    (hmem : (f, d) ∈ decls) (kind : d.kind = .constDecl)
    (hv : cvalueOf (NameScope.of pr l3 p n f d) d.cvalue (d.cvalue.length + 1) = some (v, rest)) :
    ({ name := d.name, ty := elabTy! (NameScope.of pr l3 p n f d) none d.constTy,
       value := v.renameIdents (spellOf pr l3 p n decls d.name) } : ConstItem) ∈
      (constProgramWith pr l3 p n decls other).items := by
  rw [items_eq]
  refine List.mem_map.mpr
    ⟨{ name := d.name, ty := elabTy! (NameScope.of pr l3 p n f d) none d.constTy, value := v }, ?_, rfl⟩
  refine List.mem_filterMap.mpr ⟨(f, d), List.mem_filter.mpr ⟨hmem, kind_beq kind⟩, ?_⟩
  simp only [readItem, hv, Option.map_some]

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {L : List (α × β)} {a : α} {b : β}
    (h : L.lookup a = some b) : (a, b) ∈ L := by
  induction L with
  | nil => simp [List.lookup] at h
  | cons e L ih =>
    obtain ⟨k, v⟩ := e
    cases eq : a == k with
    | false =>
      have h' : L.lookup a = some b := by simpa [List.lookup, eq] using h
      exact List.mem_cons_of_mem _ (ih h')
    | true =>
      have hb : v = b := by simpa [List.lookup, eq] using h
      rw [eq_of_beq eq, hb]
      exact List.mem_cons_self

private theorem lookup_none {α β : Type} [BEq α] [LawfulBEq α] {L : List (α × β)} {a : α}
    (h : L.lookup a = none) (b : β) (mem : (a, b) ∈ L) : False := by
  induction L with
  | nil => simp at mem
  | cons e L ih =>
    obtain ⟨k, v⟩ := e
    cases eq : a == k with
    | true => simp [List.lookup, eq] at h
    | false =>
      have h' : L.lookup a = none := by simpa [List.lookup, eq] using h
      rcases List.mem_cons.mp mem with same | mem
      · cases same; simp at eq
      · exact ih h' mem

/-- Each IDENT of a const of a module whose inventory declares each spelling
once in a domain is spelled as what its own lookup finds. -/
private theorem spell_eq (once : Modules.InventoryOnce p n)
    (sub : ∀ x ∈ decls, x ∈ Modules.inventory p n)
    {f : FileId} {d : DeclView} {x : String} {n' : ModId} {k' : String} {d' : DeclView} {cls : DeclClass}
    (hmem : (f, d) ∈ decls) (kind : d.kind = .constDecl) (hx : CVTok.ident x ∈ d.cvalue)
    (hl : lookup (NameScope.of pr l3 p n f d) (cvalueIdentUse x d.site) =
      .ok (.target (.decl (.decl n' k') d') cls)) :
    spellOf pr l3 p n decls d.name x = if n' == n then k' else (DeclRef.decl n' k').text := by
  have entry : ((d.name, x), if n' == n then k' else (DeclRef.decl n' k').text) ∈ readsOf pr l3 p n decls := by
    unfold readsOf
    refine List.mem_filterMap.mpr ⟨(d.name, x, .ok (.target (.decl (.decl n' k') d') cls)), ?_, rfl⟩
    rw [← hl]
    exact found_of hmem kind hx
  unfold spellOf
  cases hlook : (readsOf pr l3 p n decls).lookup (d.name, x) with
  | none => exact (lookup_none hlook _ entry).elim
  | some w =>
    have hw := lookup_mem hlook
    unfold readsOf at hw
    obtain ⟨⟨c1, x1, r1⟩, hfound, hr⟩ := List.mem_filterMap.mp hw
    obtain ⟨f1, d1, hmem1, kind1, rfl, hx1, rfl⟩ := found_mem hfound
    try dsimp only at hr
    split at hr
    · rename_i n2 k2 d2 cls2 hl1
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨⟨hname, rfl⟩, rfl⟩ := hr
      have same := once (f1, d1) (sub _ hmem1) (f, d) (sub _ hmem) hname (by simp only [kind1, kind])
      cases same
      rw [hl] at hl1
      cases hl1
      rfl
    · cases hr

end Program

/-! ## CONST-2 gives each const of an accepted module a value -/

section Complete

private def step (inv : Inventory) (env : ConstEnv) (c : ConstItem) : ConstEnv :=
  if env.any (·.1 == c.name) then env
  else if c.value.idents.all (fun x => env.any (·.1 == x)) then
    (match evalCV inv env c.value c.ty with
      | .ok v => env ++ [(c.name, c.ty, v)]
      | .error _ => env)
  else env

private def pass (inv : Inventory) (items : List ConstItem) (env : ConstEnv) : ConstEnv :=
  items.foldl (step inv) env

private def iter (inv : Inventory) (items : List ConstItem) (seed : ConstEnv) (k : Nat) : ConstEnv :=
  (List.range k).foldl (fun env _ => pass inv items env) seed

private def present (env : ConstEnv) (c : ConstItem) : Bool := env.any (·.1 == c.name)

private theorem iter_succ (inv : Inventory) (items : List ConstItem) (seed : ConstEnv) (k : Nat) :
    iter inv items seed (k + 1) = pass inv items (iter inv items seed k) := by
  simp only [iter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem step_cases (inv : Inventory) (env : ConstEnv) (c : ConstItem) :
    step inv env c = env ∨
      (env.any (·.1 == c.name) = false ∧ ∃ v, step inv env c = env ++ [(c.name, c.ty, v)]) := by
  cases h1 : env.any (·.1 == c.name) with
  | true =>
    left
    simp only [step, h1, eq_self_iff_true, ↓reduceIte]
  | false =>
    cases h2 : c.value.idents.all (fun x => env.any (·.1 == x)) with
    | false =>
      left
      simp only [step, h1, h2, Bool.false_eq_true, ↓reduceIte]
    | true =>
      cases h3 : evalCV inv env c.value c.ty with
      | ok v =>
        right
        refine ⟨rfl, v, ?_⟩
        simp only [step, h1, h2, h3, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]
      | error e =>
        left
        simp only [step, h1, h2, h3, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte]

private theorem foldl_grows (inv : Inventory) : ∀ (l : List ConstItem) (env : ConstEnv),
    ∃ T, l.foldl (step inv) env = env ++ T ∧
      ∀ e ∈ T, ∃ c ∈ l, e.1 = c.name ∧ env.any (·.1 == c.name) = false
  | [], env => ⟨[], by simp, by simp⟩
  | c :: l, env => by
    rcases step_cases inv env c with same | ⟨absent, v, grow⟩
    · obtain ⟨T, eq, names⟩ := foldl_grows inv l env
      refine ⟨T, by rw [List.foldl_cons, same, eq], fun e he => ?_⟩
      obtain ⟨c', hc', name, fresh⟩ := names e he
      exact ⟨c', List.mem_cons_of_mem _ hc', name, fresh⟩
    · obtain ⟨T, eq, names⟩ := foldl_grows inv l (env ++ [(c.name, c.ty, v)])
      refine ⟨(c.name, c.ty, v) :: T, by rw [List.foldl_cons, grow, eq]; simp, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨c, List.mem_cons_self, rfl, absent⟩
      · obtain ⟨c', hc', name, fresh⟩ := names e he
        refine ⟨c', List.mem_cons_of_mem _ hc', name, ?_⟩
        simp only [List.any_append, Bool.or_eq_false_iff] at fresh
        exact fresh.1

private theorem count_le {α : Type} {P Q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, P a = true → Q a = true) → (l.filter P).length ≤ (l.filter Q).length
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have ih := count_le (l := l) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    rw [List.filter_cons, List.filter_cons]
    split <;> split <;> first | omega | (simp only [List.length_cons]; omega) | (exfalso; simp_all)

private theorem count_lt {α : Type} {P Q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, P a = true → Q a = true) → (∃ a ∈ l, P a = false ∧ Q a = true) →
      (l.filter P).length < (l.filter Q).length
  | [], _, ⟨_, h, _⟩ => by simp at h
  | a :: l, h, ⟨b, hb, hpb, hqb⟩ => by
    have le := count_le (l := l) (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have ha := h a List.mem_cons_self
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [List.filter_cons, List.filter_cons, hpb, hqb]
      show (List.filter P l).length < (_ :: List.filter Q l).length
      simp only [List.length_cons]
      omega
    · have lt := count_lt (l := l) (fun c hc => h c (List.mem_cons_of_mem _ hc)) ⟨b, hb, hpb, hqb⟩
      rw [List.filter_cons, List.filter_cons]
      split <;> split <;> first | omega | (simp only [List.length_cons]; omega) | (exfalso; simp_all)

private theorem all_of_count {α : Type} {Q : α → Bool} :
    ∀ {l : List α}, l.length ≤ (l.filter Q).length → ∀ a ∈ l, Q a = true
  | [], _, _, ha => by simp at ha
  | b :: l, h, a, ha => by
    have hl := List.length_filter_le Q l
    rw [List.filter_cons] at h
    split at h
    · rename_i hq
      simp only [List.length_cons] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hq
      · exact all_of_count (by omega) a ha
    · simp only [List.length_cons] at h
      omega

private theorem pass_more {inv : Inventory} {items : List ConstItem} {env : ConstEnv}
    (moved : pass inv items env ≠ env) :
    (items.filter (present env)).length < (items.filter (present (pass inv items env))).length := by
  obtain ⟨T, eq, names⟩ := foldl_grows inv items env
  have pe : pass inv items env = env ++ T := eq
  rw [pe] at moved ⊢
  cases T with
  | nil => exact absurd (List.append_nil env) moved
  | cons e T =>
    obtain ⟨c, hc, name, fresh⟩ := names e List.mem_cons_self
    apply count_lt
    · intro a _ ha
      simp only [present] at ha ⊢
      simp [List.any_append, ha]
    · refine ⟨c, hc, fresh, ?_⟩
      simp only [present, List.any_append, Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨e, List.mem_cons_self, by simp [name]⟩)

private theorem passes {inv : Inventory} {items : List ConstItem} {seed : ConstEnv} : ∀ k,
    pass inv items (iter inv items seed k) = iter inv items seed k ∨
      k ≤ (items.filter (present (iter inv items seed k))).length
  | 0 => .inr (Nat.zero_le _)
  | k + 1 => by
    rw [iter_succ]
    rcases passes (inv := inv) (items := items) (seed := seed) k with fix | count
    · left; rw [fix, fix]
    · by_cases fix : pass inv items (iter inv items seed k) = iter inv items seed k
      · left; rw [fix, fix]
      · right
        have := pass_more fix
        omega

private theorem map_ok {r : Except CFault (List Owned)} {g : List Owned → Owned} {x : Owned}
    (ok : r.map g = .ok x) : ∃ ys, r = .ok ys := by
  cases r with
  | error => contradiction
  | ok ys => exact ⟨ys, rfl⟩

mutual
/-- A `cvalue` that defines a value names only consts its environment holds. -/
private theorem present_value {inv : Inventory} {env : ConstEnv} :
    ∀ (cv : CValue) (t : Ty) (w : Owned), evalCV inv env cv t = .ok w →
      ∀ y ∈ cv.idents, env.any (·.1 == y) = true
  | .ident x, t, w, h, y, hy => by
    obtain ⟨e, he, name, _, _⟩ := ident_eval h
    simp only [CValue.idents, List.mem_singleton] at hy
    subst hy
    exact List.any_eq_true.mpr ⟨e, he, by simp [name]⟩
  | .list items, t, w, h, y, hy => by
    rw [evalCV] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨_, he⟩ := map_ok h
    exact present_list items _ _ he y (by simpa only [CValue.idents] using hy)
  | .construct ty variant names values, t, w, h, y, hy => by
    simp only [evalCV] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    · split at h <;> try contradiction
      obtain ⟨_, he⟩ := map_ok h
      exact present_fields values _ _ _ he y (by simpa only [CValue.idents] using hy)
    · split at h <;> try contradiction
      split at h <;> try contradiction
      obtain ⟨_, he⟩ := map_ok h
      exact present_fields values _ _ _ he y (by simpa only [CValue.idents] using hy)
  | .unresolved _ _, _, _, h, _, _ => by simp [evalCV] at h
  | .num _ _, _, _, _, _, hy => by first | (simp [CValue.idents] at hy; done) | cases hy
  | .floatLit _ _, _, _, _, _, hy => by first | (simp [CValue.idents] at hy; done) | cases hy
  | .unitLit, _, _, _, _, hy => by first | (simp [CValue.idents] at hy; done) | cases hy
  | .str _, _, _, _, _, hy => by first | (simp [CValue.idents] at hy; done) | cases hy

private theorem present_list {inv : Inventory} {env : ConstEnv} :
    ∀ (vs : List CValue) (e : Ty) (ws : List Owned), evalList inv env vs e = .ok ws →
      ∀ y ∈ CValue.identsList vs, env.any (·.1 == y) = true
  | [], _, _, _, _, hy => by simp [CValue.identsList] at hy
  | c :: cs, e, _, h, y, hy => by
    rw [evalList] at h
    cases h1 : evalCV inv env c e <;> rw [h1] at h
    · contradiction
    cases h2 : evalList inv env cs e <;> rw [h2] at h
    · contradiction
    rw [CValue.identsList] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact present_value c e _ h1 y hy
    · exact present_list cs e _ h2 y hy

private theorem present_fields {inv : Inventory} {env : ConstEnv} :
    ∀ (vs : List CValue) (ts : List Ty) (fault : CFault) (ws : List Owned),
      evalFields inv env vs ts fault = .ok ws → ∀ y ∈ CValue.identsList vs, env.any (·.1 == y) = true
  | [], _, _, _, _, _, hy => by simp [CValue.identsList] at hy
  | _ :: _, [], _, _, h, _, _ => by simp [evalFields] at h
  | c :: cs, t :: ts, fault, _, h, y, hy => by
    rw [evalFields] at h
    cases h1 : evalCV inv env c t <;> rw [h1] at h
    · contradiction
    cases h2 : evalFields inv env cs ts fault <;> rw [h2] at h
    · contradiction
    rw [CValue.identsList] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact present_value c t _ h1 y hy
    · exact present_fields cs ts fault _ h2 y hy
end

/-- A pass that changes nothing leaves no item that defines a value and names
only consts already evaluated. -/
private theorem pass_grows {inv : Inventory} {items : List ConstItem} {E : ConstEnv} {c : ConstItem}
    {w : Owned} (hc : c ∈ items) (absent : E.any (·.1 == c.name) = false)
    (idents : c.value.idents.all (fun x => E.any (·.1 == x)) = true)
    (ok : evalCV inv E c.value c.ty = .ok w) (fix : pass inv items E = E) : False := by
  obtain ⟨A, B, hsplit⟩ := List.append_of_mem hc
  obtain ⟨T1, e1, _⟩ := foldl_grows inv A E
  have len := congrArg List.length fix
  rw [pass, hsplit, List.foldl_append, List.foldl_cons, e1] at len
  obtain ⟨T2, e2, _⟩ := foldl_grows inv B (step inv (E ++ T1) c)
  rw [e2] at len
  simp only [List.length_append] at len
  rcases step_cases inv (E ++ T1) c with same | ⟨_, v, grow⟩
  · rw [same] at len
    simp only [List.length_append] at len
    have empty : T1 = [] := List.length_eq_zero_iff.mp (by omega)
    subst empty
    simp only [List.append_nil] at same
    first
      | (simp [step, absent, idents, ok] at same; done)
      | (simp [step, absent, idents, ok] at same; have := congrArg List.length same; simp at this)
  · rw [grow] at len
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    omega

private theorem fault_free {inv : Inventory} {cp : ConstProgram} (accept : judgeConst2 inv cp = .accept) :
    firstFault inv (evalConsts inv cp.visible cp.items) cp.items = none := by
  simp only [judgeConst2] at accept
  split at accept <;> try contradiction
  split at accept <;> try contradiction
  split at accept <;> try contradiction
  split at accept <;> first | contradiction | assumption

private theorem ident_free {inv : Inventory} {cp : ConstProgram} (accept : judgeConst2 inv cp = .accept) :
    ∀ c ∈ cp.items, ∀ y ∈ c.value.idents, (c.name, y) ∈ cp.resolved := by
  have clean : unresolvedIdent cp = none := by
    simp only [judgeConst2] at accept
    split at accept
    · contradiction
    · assumption
  unfold unresolvedIdent at clean
  have nothing := Option.map_eq_none_iff.mp clean
  intro c hc y hy
  have hfind := List.findSome?_eq_none_iff.mp nothing c hc
  have hy' := List.find?_eq_none.mp hfind y hy
  have yes : cp.resolved.contains (c.name, y) = true := by simpa using hy'
  exact List.contains_iff_mem.mp yes

/-- In a module CONST-2 accepts, every const item has a value. -/
private theorem all_present {inv : Inventory} {seed : ConstEnv} {items : List ConstItem}
    (clean : firstFault inv (evalConsts inv seed items) items = none) :
    ∀ c ∈ items, (evalConsts inv seed items).any (·.1 == c.name) = true := by
  have eq : evalConsts inv seed items = iter inv items seed items.length := rfl
  have status := passes (inv := inv) (items := items) (seed := seed) items.length
  rw [eq] at clean ⊢
  generalize iter inv items seed items.length = E at status clean ⊢
  rcases status with fix | full
  · cases hm : items.filter (fun c => !E.any (·.1 == c.name)) with
    | nil =>
      intro c hc
      have := List.filter_eq_nil_iff.mp hm c hc
      simpa using this
    | cons h0 rest =>
      exfalso
      have hh : h0 ∈ items.filter (fun c => !E.any (·.1 == c.name)) := by
        rw [hm]; exact List.mem_cons_self
      obtain ⟨h0mem, h0absent⟩ := List.mem_filter.mp hh
      obtain ⟨w, ok⟩ : ∃ w, evalCV inv E h0.value h0.ty = .ok w := by
        simp only [firstFault, firstFaultItem] at clean
        rw [hm] at clean
        split at clean
        · simp at clean
        · simp only [List.head?_cons, Option.bind_some] at clean
          split at clean
          · simp at clean
          · rename_i w hw
            exact ⟨w, hw⟩
      exact pass_grows h0mem (by simpa using h0absent)
        (List.all_eq_true.mpr (present_value _ _ _ ok)) ok fix
  · intro c hc
    exact all_of_count full c hc

end Complete

/-! ## Each entry of CONST-2's environments is the reader's value -/

/-- The reader's value `v` of const `d`, which `r` names, at the integer
type its declaration writes. -/
private abbrev Reads (sc : NameScope) (r : DeclRef) (d : DeclView) (t : Ty) (v : Owned) : Prop :=
  writtenIntTy d.constTy = some t ∧ ∃ F, namedConstValue sc F r d = some v

private abbrev IsInt (t : Ty) : Prop := ∃ b s, t = .int b s

/-- What an entry for const `k` of module `n` holds: that const's declared
type, and at an integer type the reader's value of it. -/
private abbrev Holds (sc : NameScope) (n : ModId) (k : String) (t : Ty) (v : Owned) : Prop :=
  ∃ f d, (f, d) ∈ Modules.inventory sc.p n ∧ d.kind = .constDecl ∧ d.name = k ∧
    t = elabTy! (NameScope.of sc.pr sc.l3 sc.p n f d) none d.constTy ∧
    (IsInt t → Reads sc (.decl n k) d t v)

/-- An entry of module `n`'s environment: one of its own consts, by its name,
or another module's, by that const's identity. -/
private abbrev Good (sc : NameScope) (n : ModId) (e : String × Ty × Owned) : Prop :=
  (constName e.1 = true → Holds sc n e.1 e.2.1 e.2.2) ∧
    ∀ n' k', e.1 = (DeclRef.decl n' k').text → constName k' = true → Holds sc n' k' e.2.1 e.2.2

/-- A const an IDENT's lookup finds: a const of a module of the bound unit
whose inventory declares each spelling once in a domain. -/
private structure Target (sc : NameScope) (n : ModId) (d : DeclView) : Prop where
  kind : d.kind = .constDecl
  listed : ∃ f, (f, d) ∈ Modules.inventory sc.p n
  unit : n ∈ sc.p.unitModules
  once : Modules.InventoryOnce sc.p n

/-- What an accepted module's checks give its const declarations. -/
private structure Facts (sc : NameScope) (n : ModId) : Prop where
  once : Modules.InventoryOnce sc.p n
  targets : ∀ f d, (f, d) ∈ Modules.inventory sc.p n → d.kind = .constDecl → ∀ x, CVTok.ident x ∈ d.cvalue →
    ∀ found : Found, lookup (NameScope.of sc.pr sc.l3 sc.p n f d) (cvalueIdentUse x d.site) = .ok found →
      ∃ n' d', found = .target (.decl (.decl n' d'.name) d') .namedConst ∧ Target sc n' d'
  resolves : ∀ f d x, (f, d) ∈ Modules.inventory sc.p n → d.kind = .constDecl → d.cvalue = [.ident x] →
    ∃ found, lookup (NameScope.of sc.pr sc.l3 sc.p n f d) (cvalueIdentUse x d.site) = .ok found

private theorem text_name {n : ModId} {k : String} (h : constName (DeclRef.decl n k).text = true) : False := by
  have colon : ':' ∈ (DeclRef.decl n k).text.toList := by
    simp [Modules.DeclRef.text, Modules.declarationKey, String.toList_append,
      show (":").toList = [':'] by rfl]
  have yes : (DeclRef.decl n k).text.toList.contains ':' = true := List.contains_iff_mem.mpr colon
  unfold constName at h
  rw [yes] at h
  first | cases h | simp at h

/-- What an IDENT's lookup in a const of a module with `Facts` finds. -/
private theorem target_of {sc : NameScope} {n : ModId} (facts : Facts sc n) {f : FileId} {d : DeclView}
    {x : String} {n' : ModId} {k' : String} {d' : DeclView} {cls : DeclClass}
    (hmem : (f, d) ∈ Modules.inventory sc.p n) (kind : d.kind = .constDecl) (hx : CVTok.ident x ∈ d.cvalue)
    (hl : lookup (NameScope.of sc.pr sc.l3 sc.p n f d) (cvalueIdentUse x d.site) =
      .ok (.target (.decl (.decl n' k') d') cls)) :
    k' = d'.name ∧ cls = .namedConst ∧ Target sc n' d' := by
  obtain ⟨n'', d'', heq, target⟩ := facts.targets f d hmem kind x hx _ hl
  cases heq
  exact ⟨rfl, rfl, target⟩

private theorem facts_of {sc : NameScope} {u : Modules.BoundUnit} (src : SourceFormat sc.p)
    (hu : Modules.boundUnit sc.p = .ok u)
    (reports : ∀ n ∈ sc.p.unitModules, ModuleReports sc.pr sc.l3 sc.p n)
    {n : ModId} (hn : n ∈ sc.p.unitModules) : Facts sc n where
  once := inventoryConditionsGiveOnce sc.pr sc.l3 sc.p n (reports n hn).inventory
  targets := by
    intro f d hmem kind x hx found hl
    obtain ⟨hf, hd⟩ := unlisted hmem
    rcases found_const (u := cvalueIdentUse x d.site) (name := x) rfl rfl
        (fun c hc => by simp [cvalueIdentUse] at hc; exact .inl hc) hl with
      ⟨l, rfl, hloc, hcls⟩ | ⟨r, d', rfl, kind', md, hres⟩
    · exact (local_not_const hloc (by simpa [cvalueIdentUse] using hcls)).elim
    · obtain ⟨n', f', rfl, hf', hd'⟩ := located_record src hf (Resolution.name_located hres)
      have v : Selection.InUnit u (NameScope.of sc.pr sc.l3 sc.p n f d) :=
        ⟨hu, by rw [← unit_eq hu]; exact hn, hf, hd⟩
      have hn' : n' ∈ sc.p.unitModules := by
        rw [unit_eq hu]; exact v.declaration (Or.inl rfl) hl
      exact ⟨n', d', rfl, ⟨kind', ⟨f', inventory_of hf' hd' kind'⟩, hn',
        inventoryConditionsGiveOnce sc.pr sc.l3 sc.p n' (reports n' hn').inventory⟩⟩
  resolves := by
    intro f d x hmem kind hcv
    have once : Modules.InventoryOnce sc.p n :=
      inventoryConditionsGiveOnce sc.pr sc.l3 sc.p n (reports n hn).inventory
    obtain ⟨writes, accept⟩ := Resolution.const_accept (reports n hn)
    have clean := ident_free accept
    have hread : cvalueOf (NameScope.of sc.pr sc.l3 sc.p n f d) d.cvalue (d.cvalue.length + 1) =
        some (.ident x, []) := by
      rw [hcv] <;> rfl
    have hc := decl_item (pr := sc.pr) (l3 := sc.l3) (p := sc.p) (n := n)
      (decls := Modules.inventory sc.p n)
      (other := interfaceConstEnv sc.pr sc.l3 sc.p (Inventory.ofProgram sc.pr sc.l3 sc.p)
        (interfaceDepth sc.p)) hmem kind hread
    have hres := clean _ hc (spellOf sc.pr sc.l3 sc.p n (Modules.inventory sc.p n) d.name x)
      (by simp [CValue.renameIdents, CValue.idents])
    have hres' : _ ∈ (constProgramWith sc.pr sc.l3 sc.p n (Modules.inventory sc.p n)
        (interfaceConstEnv sc.pr sc.l3 sc.p (Inventory.ofProgram sc.pr sc.l3 sc.p)
          (interfaceDepth sc.p))).resolved := hres
    rw [resolved_eq] at hres'
    obtain ⟨⟨c1, x1, r1⟩, hfound, hr⟩ := List.mem_filterMap.mp hres'
    obtain ⟨f1, d1, hmem1, kind1, rfl, hx1, rfl⟩ := found_mem hfound
    try dsimp only at hr
    split at hr
    · rename_i found hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      have same := once (f1, d1) hmem1 (f, d) hmem hr.1 (by simp only [kind1, kind])
      cases same
      rw [hcv, List.mem_singleton] at hx1
      cases hx1
      exact ⟨found, hl⟩
    · cases hr

section Environments

variable {sc : NameScope} {n : ModId} {decls : List (FileId × DeclView)} {other : ModId → ConstEnv}

private theorem visible_good (src : SourceFormat sc.p) (sub : ∀ x ∈ decls, x ∈ Modules.inventory sc.p n)
    (facts : Facts sc n) (others : ∀ n' ∈ sc.p.unitModules, ∀ e ∈ other n', Good sc n' e) :
    ∀ e ∈ (constProgramWith sc.pr sc.l3 sc.p n decls other).visible, Good sc n e := by
  intro e he
  rw [visible_eq] at he
  obtain ⟨⟨c, x, r⟩, hfound, hv⟩ := List.mem_filterMap.mp he
  obtain ⟨f, d, hmem, kind, rfl, hx, rfl⟩ := found_mem hfound
  try dsimp only at hv
  split at hv
  · rename_i n2 k2 d2 cls2 hl
    split at hv
    · cases hv
    · obtain ⟨⟨k0, t, w⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨rfl, rfl, target⟩ := target_of facts (sub _ hmem) kind hx hl
      have named := List.find?_some hfind
      have hk0 : k0 = d2.name := eq_of_beq named
      subst hk0
      obtain ⟨f', hlisted'⟩ := target.listed
      obtain ⟨_, hd'⟩ := unlisted hlisted'
      have cname' := (const_shape (src.shape f' d2 hd') target.kind).1
      have holds := (others n2 target.unit _ (List.mem_of_find?_eq_some hfind)).1 cname'
      refine ⟨fun bad => (text_name (n := n2) (k := d2.name) bad).elim, fun n'' k'' eq _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := Names.key_injective (m := n2) (s := d2.name) (n := n'') (t := k'') eq
      exact holds
  · cases hv

private theorem item_good {inv : Inventory} {env : ConstEnv} {c : ConstItem} {v : Owned}
    (src : SourceFormat sc.p) (sub : ∀ x ∈ decls, x ∈ Modules.inventory sc.p n) (facts : Facts sc n)
    (good : ∀ e ∈ env, Good sc n e)
    (hc : c ∈ (constProgramWith sc.pr sc.l3 sc.p n decls other).items)
    (ok : evalCV inv env c.value c.ty = .ok v) : Good sc n (c.name, c.ty, v) := by
  obtain ⟨f, d, v0, rest, hmem, kind, hread, rfl⟩ := item_mem hc
  have hlisted := sub _ hmem
  obtain ⟨_, hd⟩ := unlisted hlisted
  obtain ⟨cname, tokens, vals⟩ := const_shape (src.shape f d hd) kind
  refine ⟨fun _ => ⟨f, d, hlisted, kind, rfl, rfl, ?_⟩, fun n' k' eq _ => ?_⟩
  · rintro ⟨b, s, hint⟩
    try dsimp only at hint ok ⊢
    have written := elab_int tokens hint
    rw [hint] at ok ⊢
    have hs := scope_of (sc := sc) facts.once hlisted kind
    refine ⟨written, ?_⟩
    obtain ⟨tok, more, hcv⟩ : ∃ tok more, d.cvalue = tok :: more := by
      cases h : d.cvalue with
      | nil => rw [h] at vals; simp [values] at vals
      | cons tok more => exact ⟨tok, more, rfl⟩
    rw [hcv] at hread vals
    rcases int_cvalue hread ok with ⟨i, suffix, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · have empty := single_num vals
      subst empty
      refine ⟨1, value_num (F := 0) kind written hs hcv ?_⟩
      simp only [cvalueNum, CValue.renameIdents] at ok ⊢
      simp only [evalCV] at ok ⊢
      exact ok
    · have empty := single_ident vals
      subst empty
      have hx : CVTok.ident x ∈ d.cvalue := by rw [hcv]; exact List.mem_singleton.mpr rfl
      obtain ⟨found, hl⟩ := facts.resolves f d x hlisted kind hcv
      obtain ⟨n', d', rfl, target⟩ := facts.targets f d hlisted kind x hx _ hl
      have spell := spell_eq facts.once sub hmem kind hx hl
      simp only [CValue.renameIdents, spell] at ok
      obtain ⟨⟨y, ty', w⟩, he, hname, hty, hw⟩ := ident_eval ok
      have ty_eq : ty' = .int b s := int_beq hty
      try dsimp only at hname hw
      subst ty_eq
      subst hw
      obtain ⟨f', hlisted'⟩ := target.listed
      obtain ⟨_, hd'⟩ := unlisted hlisted'
      have cname' := (const_shape (src.shape f' d' hd') target.kind).1
      have holds : Holds sc n' d'.name (.int b s) w := by
        by_cases same : n' = n
        · subst same
          simp at hname
          subst hname
          exact (good _ he).1 cname'
        · simp [same] at hname
          exact (good _ he).2 n' d'.name hname cname'
      obtain ⟨f2, d2, hmem2, kind2, name2, _, reads2⟩ := holds
      have same := target.once (f2, d2) hmem2 (f', d') hlisted' name2 (by simp only [kind2, target.kind])
      cases same
      obtain ⟨written', F, hF⟩ := reads2 ⟨b, s, rfl⟩
      exact ⟨F + 1, value_ident kind written hs hcv hl written' hF ident_int⟩
  · exact (text_name (n := n') (k := k') (by rw [← show d.name = (DeclRef.decl n' k').text from eq]; exact cname)).elim

private theorem env_good {inv : Inventory} (src : SourceFormat sc.p)
    (sub : ∀ x ∈ decls, x ∈ Modules.inventory sc.p n) (facts : Facts sc n)
    (others : ∀ n' ∈ sc.p.unitModules, ∀ e ∈ other n', Good sc n' e) :
    ∀ e ∈ evalConsts inv (constProgramWith sc.pr sc.l3 sc.p n decls other).visible
      (constProgramWith sc.pr sc.l3 sc.p n decls other).items, Good sc n e := by
  unfold evalConsts
  apply Resolution.preserveConstEnv (P := fun env => ∀ e ∈ env, Good sc n e)
    (visible_good src sub facts others)
  intro env _ _ good
  apply Resolution.preserveConstEnv (P := fun env => ∀ e ∈ env, Good sc n e) good
  intro env' c hc good'
  try dsimp only
  split
  · exact good'
  · split
    · split
      · rename_i v ok
        intro e he
        rcases List.mem_append.mp he with old | new
        · exact good' e old
        · rw [List.mem_singleton.mp new]
          exact item_good src sub facts good' hc ok
      · exact good'
    · exact good'

end Environments

private theorem interface_good {sc : NameScope} {inv : Inventory} (src : SourceFormat sc.p)
    (facts : ∀ n ∈ sc.p.unitModules, Facts sc n) :
    ∀ depth, ∀ n ∈ sc.p.unitModules, ∀ e ∈ interfaceConstEnv sc.pr sc.l3 sc.p inv depth n, Good sc n e := by
  intro depth
  induction depth with
  | zero => intro n _ e he; simp [interfaceConstEnv] at he
  | succ depth ih =>
    intro n hn e he
    simp only [interfaceConstEnv] at he
    exact env_good src (fun x hx => (List.mem_filter.mp hx).1) (facts n hn) ih e he

/-- In an accepted program, the reader's value of a const argument's name of
an integer type is the value CONST-2's evaluation of the const's module gives
that const. -/
theorem constNameInt_module {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Modules.Program}
    {u : Modules.BoundUnit} (passed : ModulesPass pr l3 sel p u) {m : ModId} (hm : m ∈ p.unitModules)
    {f : FileId} {d : DeclView} (hfd : (f, d) ∈ moduleDecls p m) {s : String} {pt : Point}
    {site : Site} {t : Modules.Target} {cls : DeclClass} {b : Nat} {sg : Bool}
    (hl : lookup (NameScope.of pr l3 p m f d) (constNameUse s pt site) = .ok (.target t cls))
    (hty : ∀ tt, ctermTy (NameScope.of pr l3 p m f d) pt site (.name s) = some tt → tt = .int b sg) :
    ∃ n d' writes v, t = .decl (.decl n d'.name) d' ∧ cls = .namedConst ∧
      judgeConst2 (Inventory.ofProgram pr l3 p)
        (constProgramOf pr l3 p (Inventory.ofProgram pr l3 p) n writes) = .accept ∧
      (d'.name, Ty.int b sg, v) ∈ evalConsts (Inventory.ofProgram pr l3 p)
        (constProgramOf pr l3 p (Inventory.ofProgram pr l3 p) n writes).visible
        (constProgramOf pr l3 p (Inventory.ofProgram pr l3 p) n writes).items ∧
      namedConstValue (NameScope.of pr l3 p m f d)
        (FullArguments.bound (NameScope.of pr l3 p m f d).p + 1) (.decl n d'.name) d' = some v := by
  have src := passed.source
  obtain ⟨u', hu⟩ := typedUnitOk passed.raw.bound
  have units := unit_eq hu
  have reports : ∀ k ∈ p.unitModules, ModuleReports pr l3 p k :=
    fun k hk => (moduleReportSources pr l3 sel p u passed k hk).2
  obtain ⟨hf, hd⟩ := decl_listed hfd
  obtain ⟨r, d', rfl, rfl, kind', md, hres⟩ :=
    target_const (u := constNameUse s pt site) (name := s) rfl rfl
      (fun c hc => by simpa [constNameUse] using hc) hl
  obtain ⟨n, f', rfl, hf', hd'⟩ := located_record src hf (Resolution.name_located hres)
  have listed' := inventory_of hf' hd' kind'
  have v : Selection.InUnit u' (NameScope.of pr l3 p m f d) := ⟨hu, by rw [← units]; exact hm, hf, hd⟩
  have hn : n ∈ p.unitModules := by rw [units]; exact v.declaration (Or.inl rfl) hl
  have facts : ∀ k ∈ p.unitModules, Facts (NameScope.of pr l3 p m f d) k :=
    fun k hk => facts_of (sc := NameScope.of pr l3 p m f d) src hu reports hk
  have once := (facts n hn).once
  obtain ⟨cname', _, vals'⟩ := const_shape (src.shape f' d' hd') kind'
  have hty' := hty _ (cterm_of hl (constant_scope (sc := NameScope.of pr l3 p m f d) once listed' kind'))
  obtain ⟨writes, accept⟩ := Resolution.const_accept (reports n hn)
  obtain ⟨v0, hread⟩ := Resolution.cvalue_read (sc := NameScope.of pr l3 p n f' d') vals'
  have hc := decl_item (pr := pr) (l3 := l3) (p := p) (n := n) (decls := Modules.inventory p n)
    (other := interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) (interfaceDepth p))
    listed' kind' hread
  have present := all_present (fault_free accept) _ hc
  obtain ⟨⟨k, ty, val⟩, he, name⟩ := List.any_eq_true.mp present
  obtain rfl : k = d'.name := eq_of_beq name
  have good := env_good (sc := NameScope.of pr l3 p m f d) (inv := Inventory.ofProgram pr l3 p)
    (decls := Modules.inventory p n)
    (other := interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) (interfaceDepth p))
    src (fun x hx => hx) (facts n hn)
    (interface_good (sc := NameScope.of pr l3 p m f d) src facts _) _ he
  obtain ⟨f2, d2, hmem2, kind2, name2, ty2, reads2⟩ := good.1 cname'
  have same := once (f2, d2) hmem2 (f', d') listed' name2 (by simp only [kind2, kind'])
  obtain ⟨hf2, hd2⟩ := Prod.mk.inj same
  rw [hf2, hd2] at ty2
  rw [hd2] at reads2
  have hint : ty = .int b sg := ty2.trans hty'
  subst hint
  obtain ⟨_, F, hF⟩ := reads2 ⟨b, sg, rfl⟩
  exact ⟨n, d', writes, val, rfl, rfl, accept, he, value_bound hF⟩

end L3.ConstNames

/-- #1551. CONST-1 reads the value CONST-2 gives a const argument's name of
the receiver's integer type. -/
theorem constNameValues : ConstNameValues := by
  intro pr l3 sel p u passed m hm f d hfd
  try dsimp only
  intro s pt site t cls ty hl hint hty
  obtain ⟨b, sg, rfl⟩ : ∃ b sg, ty = .int b sg := by
    cases ty with
    | int b sg => exact ⟨b, sg, rfl⟩
    | _ => first | (simp [Ty.intRange?] at hint; done) | cases hint
  obtain ⟨n, d', writes, v, rfl, rfl, _, _, hv⟩ := L3.ConstNames.constNameInt_module passed hm hfd hl hty
  obtain ⟨b', s', x, rfl⟩ := L3.ConstNames.value_int hv
  exact ⟨x, by simp only [constNameInt, hl, namedConstInt, hv]⟩

end Kernel
