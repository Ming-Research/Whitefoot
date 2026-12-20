import Whitefoot.TypeProof.Domains

/-! # FN-3 expansion and the two numberings of FN-2 parameters -/

namespace Kernel
namespace L3

open Modules (DeclRef Site TyW Inst)

def functionHeader (sc : NameScope) : DeclRef → Option (List Kind)
  | .decl m n => (boundaryScope sc.pr sc.l3 sc.p (.decl m n)).map header
  | .prel n =>
    if sc.l3.exchange n then some [.ty]
    else (sc.l3.prelSig n).map fun sig =>
      (expandParams (preludeScope sc.pr sc.l3 n sig) sig.generics).map kindOf

/-- OP-10 supplies the exchange parameter only at a direct call.
Both a raw function argument and a binding entry use the PRE-1 header. -/
def directHeader (sc : NameScope) (r : DeclRef) : Option (List Kind) :=
  match r with
  | .prel n => if sc.l3.exchange n then some [] else functionHeader sc r
  | _ => functionHeader sc r

def fitsNominal (sc : NameScope) (id : DeclId) (xs : List Argument) : Bool :=
  let ks := xs.map Argument.kind
  (nominalHeader sc id).any fun expected =>
    ks == expected || (ks ++ [.const] == expected && hasRuntimeCapacity id)

def constInScope (nc : Nat) : CArg → Bool
  | .param j => decide (j < nc)
  | .op _ a b => constInScope nc a && constInScope nc b
  | _ => true

mutual
/-- The scope stays that of the writer through all nested arguments.
Each application looks up its own receiving header. -/
def fullArgument (sc : NameScope) (ks : List Kind) : Argument → Bool
  | .nominal id xs => fitsNominal sc id xs && fullList sc ks xs
  | .function r xs => functionHeader sc r == some (xs.map Argument.kind) && fullList sc ks xs
  | .typeParam j => (ordinal? ks .ty j).isSome
  | .fnParam j => (ordinal? ks .fn j).isSome
  | .constant c => constInScope (ks.count .const) c
  | _ => true

def fullList (sc : NameScope) (ks : List Kind) : List Argument → Bool
  | [] => true
  | a :: xs => fullArgument sc ks a && fullList sc ks xs
end

def fullCall (sc : NameScope) : Argument → Bool
  | .function r xs => directHeader sc r == some (xs.map Argument.kind) && fullList sc (header sc) xs
  | .fnParam j => fullArgument sc (header sc) (.fnParam j)
  | _ => false

/-- The index of the introduction in the written header and the offset
within its expansion. An ordinary parameter contributes offset zero. -/
def origins (sc : NameScope) : List (Nat × Nat) :=
  (Modules.indexed sc.d.header.generics).flatMap fun (i, g) =>
    (List.range (expandParams sc [g]).length).map fun j => (i, j)

def parameters (sc : NameScope) : List (Position × Nat × Nat) :=
  (positions (header sc)).zip (origins sc)

def constants (xs : List Argument) : List CArg :=
  xs.filterMap fun | .constant c => some c | _ => none

mutual
/-- The part used for property lookup. It holds no function argument a
nominal argument writes; instance identity is taken up to the same
erasure (`Argument.erase`). -/
def typePart : Argument → Option Ty
  | .typeParam j => some (.param j)
  | .int b s => some (.int b s)
  | .float b => some (.float b)
  | .unit => some .unit
  | .nominal d xs => some (.named d (typeParts xs) (constants xs))
  | _ => none

def typeParts : List Argument → List Ty
  | [] => []
  | a :: xs => (typePart a).toList ++ typeParts xs
end

def actual (xs : List Argument) (k : Kind) (j : Nat) : Option Argument :=
  (xs.filter fun x => x.kind == k)[j]?

mutual
def substitute (xs : List Argument) : Argument → Option Argument
  | .typeParam j => actual xs .ty j
  | .fnParam j => actual xs .fn j
  | .constant c => some (.constant (c.subst (constants xs)))
  | .function r ys => (substituteList xs ys).map (.function r)
  | .nominal d ys => (substituteList xs ys).map (.nominal d)
  | a => some a

def substituteList (xs : List Argument) : List Argument → Option (List Argument)
  | [] => some []
  | a :: ys => do
    let b ← substitute xs a
    let zs ← substituteList xs ys
    return b :: zs
end

/-- An interface use forwards the binders followed by its member
parameters. The binding case of Expands instead reads each entry in
the declaring scope of the binding. -/
def forwards (sc : NameScope) (gi : Nat) (g : Modules.Generic) : List Argument :=
  g.binders.map (fun b =>
    if Modules.isTypeId b then Argument.typeParam (typeParamIndex sc.d b)
    else .constant (.param (constParamIndex sc.d b))) ++
  (Modules.indexed (fnBinders sc)).filterMap fun (j, n) =>
    if n.startsWith s!"#{gi}." then some (.fnParam j) else none

/-- A relation on the written items, independent of the instance
encoder. Reading a binding in its own scope and a nested argument at
the point of the enclosing use keeps the two substitutions separate.
Only the complete interface application and ordered membership can
contribute positions to a use. The application fills the interface's
written header, which holds only type and const parameters [FN-3]. The
declaration checks its own items even when that list does not match the
header. A name in an argument list names a group before a type, as
`expandItemAt` reads it. An item has at most one expanded list even
though `append` with an empty tail can repeat a derivation. -/
inductive Expands : NameScope → Point → Site → List TyW → List Argument → Prop where
  | nil (sc pt site) : Expands sc pt site [] []
  | append (sc pt site x xs ys zs) :
      Expands sc pt site [x] ys → Expands sc pt site xs zs →
      Expands sc pt site (x :: xs) (ys ++ zs)
  | const (sc pt site c a) : elabConst sc pt site c = .ok a →
      Expands sc pt site [[.const c]] [.constant a]
  | atom (sc pt site w t a) :
      (∀ q n rest, w = Modules.WTok.name q n :: rest → groupTarget sc pt site q = none) →
      elabTy sc pt site w = .ok t →
      (∀ d ts cs, t ≠ .named d ts cs) → typePart a = some t →
      Expands sc pt site [w] [a]
  | nominal (sc pt site q n) (rest : TyW) (items d ts cs args) :
      groupTarget sc pt site q = none →
      takeItems (rest.length + 1) n rest = some (items, []) →
      elabTy sc pt site (.name q n :: rest) = .ok (.named d ts cs) →
      Expands sc pt site items args →
      Expands sc pt site [.name q n :: rest] [.nominal d args]
  | formal (sc : NameScope) (pt site) (q : Modules.Path) (a : Nat) (rest : TyW) (qualifier) (j : Nat) :
      takeItems (rest.length + 1) a rest = some (qualifier, []) →
      fnArgTarget sc q pt site qualifier = .ok (.formal j) →
      Expands sc pt site [.fnArg q 0 a :: rest] [.fnParam j]
  | function (sc : NameScope) (pt site) (q : Modules.Path) (n : Nat) (rest : TyW) (items target r args) :
      fnArgTarget sc q pt site = .ok target →
      target.ordinaryRef = some r →
      (target.takesArguments sc || n == 0) = true →
      takeItems (rest.length + 1) n rest = some (items, []) →
      Expands sc pt site items args →
      Expands sc pt site [.fnArg q n :: rest] [.function r args]
  | boundMember (sc pt site q r b j src args selected) :
      fnArgTarget sc q pt site = .ok (.member r b j) →
      scopeOf sc r b = some src →
      Expands sc pt site [[.name { q with comps := q.comps.dropLast } 0]] args →
      bindingMemberArg b j args = some selected →
      selected.kind = .fn →
      Expands sc pt site [[.fnArg q 0]] [selected]
  | binding (sc pt site q r b bsc target items dst args entries) :
      groupTarget sc pt site q = some (.binding r b) →
      scopeOf sc r b = some bsc → b.bindsTo = some (target, items) →
      BindingTarget bsc target dst →
      Expands bsc none (b.sitesAt 0 0 b.site).argument items args →
      args.map (some ·.kind) = interfacePositions dst.d →
      b.entries.map (·.member) = dst.d.members.map (·.name) →
      Expands bsc none b.site (b.entries.map entryItem) entries →
      Expands sc pt site [[.name q 0]] (args ++ entries)
  | group (sc pt site q n) (rest : TyW) (items r d gi g) :
      groupTarget sc pt site q = some (.iface r d) →
      takeItems (rest.length + 1) n rest = some (items, []) →
      introductionOf sc r items = some (gi, g) →
      Expands sc pt site [.name q n :: rest] (forwards sc gi g)

/-- Zero-width groups have a written head. An absent item cannot be
skipped, even when a later item supplies a complete token stream. -/
theorem Expands.noEmptyItem {sc pt s ws xs} (h : Expands sc pt s ws xs) : [] ∉ ws := by
  induction h with
  | append _ _ _ _ _ _ _ _ _ first rest =>
    intro mem
    exact (List.mem_cons.mp mem).elim (fun eq => first (List.mem_singleton.mpr eq)) rest
  | atom sc pt s w t a _ read _ _ =>
    intro mem
    have eq := List.mem_singleton.mp mem
    subst w
    change (Except.error none : Except (Option Modules.Rejection) Ty) = .ok t at read
    cases read
  | _ => simp

theorem Expands.entryIntact {sc pt s xs} {e : Modules.BindEntry}
    (h : Expands sc pt s [entryItem e] xs) : EntryIntact e := by
  by_cases ok : EntryIntact e
  · exact ok
  · exact False.elim (h.noEmptyItem (by simp [entryItem, ok]))

/-- The function identity includes its complete ordered substitution. -/
structure Instance where
  fn : DeclRef
  args : List Argument

def root (r : DeclRef) : Instance := ⟨r, []⟩

mutual
/-- An argument with the function arguments a nominal argument writes
removed, at every depth; a function argument keeps its own arguments,
erased in turn. The model's types hold no function argument (`Ty.named`),
no instance check reads one, and no call reaches a function through a type
argument, so the instance key is taken up to this erasure. -/
def Argument.erase : Argument → Argument
  | .nominal d xs => .nominal d (eraseArgs true xs)
  | .function r xs => .function r (eraseArgs false xs)
  | a => a

/-- A list's arguments erased; a nominal's list (`inNominal`) also loses its
function arguments. -/
def eraseArgs (inNominal : Bool) : List Argument → List Argument
  | [] => []
  | a :: xs => if inNominal && a.kind == .fn then eraseArgs inNominal xs else a.erase :: eraseArgs inNominal xs
end

/-- An instance with its arguments erased: its own function arguments stay. -/
def Instance.erase (i : Instance) : Instance := ⟨i.fn, eraseArgs false i.args⟩

mutual
/-- Compare argument order after erasure. -/
def keptKinds : List Argument → List Argument → Bool
  | [], [] => true
  | a :: xs, b :: ys => keptKind a b && keptKinds xs ys
  | _, _ => false

def keptKind : Argument → Argument → Bool
  | .function _ xs, .function _ ys => keptKinds xs ys
  | .nominal d xs, .nominal e ys =>
    d != e || xs.length != ys.length || keptKinds xs ys
  | a, b => a.kind == b.kind
end

theorem keptKind_kind {a b : Argument} (h : keptKind a b = true) : a.kind = b.kind := by
  cases a <;> cases b <;> first | rfl | exact beq_iff_eq.mp h

theorem keptKinds_map {xs ys : List Argument} (h : keptKinds xs ys = true) :
    xs.map Argument.kind = ys.map Argument.kind := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      rw [keptKinds, Bool.and_eq_true] at h
      rw [List.map_cons, List.map_cons, keptKind_kind h.1, ih h.2]

/-- The kinds at corresponding positions in the instance and its function
arguments agree. At a nominal, the projected type already distinguishes
different declarations and different counts of retained arguments (including
the two capacity forms). Otherwise it needs their order too. -/
def sameKinds (xs ys : List Argument) : Bool :=
  keptKinds (eraseArgs false xs) (eraseArgs false ys)

mutual
/-- The type parts of an argument list and of its function arguments' own
lists, at every depth the erasure keeps. -/
def keptTypeParts : List Argument → List Ty
  | [] => []
  | a :: xs => keptTypePart a ++ keptTypeParts xs

def keptTypePart : Argument → List Ty
  | .function _ xs => keptTypeParts xs
  | a => (typePart a).toList
end

/-- The instance key part L13 reads, which Arguments supplies. Consumers
read types and consts back from it by `instanceArgs`; no statement needs an
inverse of the key or of an argument's tokens, which the typed view cannot
have: `u8` as a type argument and a const named `u8` that CONST-2 gives no
value write one token (`Ty.toTyRef`, `CArg.toTyRef`). -/
structure Encoding where
  pack : Instance → Inst

/-- The function arguments of a list, each as the instance it names: its
function with its own complete argument list. -/
def fnActualsOf (xs : List Argument) : List Instance :=
  xs.filterMap fun
    | .function r ys => some ⟨r, ys⟩
    | _ => none

/-- The type and const arguments of a closed list as part L13's key holds
them: its types, then its consts, each in prefix order. -/
def keyTys (xs : List Argument) : List Modules.TyRef :=
  (typeParts xs).map (Ty.toTyRef 0) ++ (constants xs).map (CArg.toTyRef 0)

/-- The function arguments of a closed list as keys, each with its own at
every depth (`encoding`). -/
def encodeFns : List Argument → List Inst
  | [] => []
  | .function r ys :: xs => ⟨r, keyTys ys, encodeFns ys⟩ :: encodeFns xs
  | _ :: xs => encodeFns xs

/-- The instance key of a closed instance: its function, its type and const
arguments (`keyTys`), and its function arguments' keys (`encodeFns`). A
function argument a nominal argument writes is in no key, as `typePart`
holds none. -/
def encoding : Encoding := ⟨fun i => ⟨i.fn, keyTys i.args, encodeFns i.args⟩⟩

/-- The key preserves the function. For two closed, applied instances of
the same function whose argument lists satisfy `sameKinds`, the keys are
equal exactly when the instances agree up to `Argument.erase`. `Expands`
determines a unique list whose projections agree with `expandArgs`. A closed
instance's key holds its type and const arguments, which `instanceArgs`
reads back, and the keys of its function arguments, each with its own at
every depth. -/
def EncodingFaithful (enc : Encoding) : Prop :=
  (∀ r, enc.pack (root r) = ⟨r, [], []⟩) ∧
  (∀ i, (enc.pack i).fn = i.fn) ∧
  (∀ inv (i j : Instance), Declarations inv → i.fn = j.fn → sameKinds i.args j.args = true →
    closedArgs i.args = true → closedArgs j.args = true →
    (∀ t ∈ keptTypeParts i.args, Applied inv t) → (∀ t ∈ keptTypeParts j.args, Applied inv t) →
    (enc.pack i = enc.pack j ↔ i.erase = j.erase)) ∧
  (∀ sc pt site ws xs ys, Expands sc pt site ws xs → Expands sc pt site ws ys → xs = ys) ∧
  (∀ sc pt site ws xs, Expands sc pt site ws xs →
    ∃ expanded, expandArgs sc pt site ws = (some expanded, []) ∧
    XArg.types expanded = typeParts xs ∧ XArg.consts expanded = constants xs ∧
    expanded.map XArg.kind = xs.map fun a => a.kind.text) ∧
  (∀ i : Instance, closedArgs i.args = true → (enc.pack i).fns = (fnActualsOf i.args).map enc.pack) ∧
  ∀ inv (i : Instance), Declarations inv → closedArgs i.args = true →
    (∀ t ∈ typeParts i.args, Applied inv t) →
    instanceArgs inv (typeParts i.args).length (enc.pack i).tys =
      some (typeParts i.args, constants i.args)

theorem kind_text_injective {a b : Kind} (h : a.text = b.text) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem kind_texts_eq {xs ys : List Kind} :
    xs.map Kind.text = ys.map Kind.text ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      simp only [List.map_cons, List.cons.injEq, ih]
      exact and_congr ⟨kind_text_injective, congrArg Kind.text⟩ Iff.rfl

/-- Recover typed positions from the encoding's diagnostic spellings. -/
theorem EncodingFaithful.expandedKinds {enc : Encoding} (h : EncodingFaithful enc)
    {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW} {xs : List Argument}
    (ex : Expands sc pt s ws xs) :
    ∃ args, expandArgs sc pt s ws = (some args, []) ∧ args.map XArg.kindOf = xs.map Argument.kind := by
  obtain ⟨args, eq, _, _, kinds⟩ := h.2.2.2.2.1 sc pt s ws xs ex
  refine ⟨args, eq, kind_texts_eq.mp ?_⟩
  rw [List.map_map, List.map_map]
  exact kinds

def Numbering (ks : List Kind) : Prop :=
  (positions ks).length = ks.length ∧
  (∀ (i : Nat) (k : Kind), ks[i]? = some k →
    (positions ks)[i]? = some (Position.mk i k ((ks.take i).count k))) ∧
  (∀ (i : Nat) (k : Kind) (j : Nat),
    ordinal? ks k j = some i ↔ (positions ks)[i]? = some (Position.mk i k j)) ∧
  ∀ xs : List Argument, xs.map Argument.kind = ks →
    ∀ p ∈ positions ks, substitute xs (.formal p.kind p.index) = xs[p.ordinal]?

end L3

/-- Both prefix readers must leave the exact tail. The instance reader
consumes whole arguments, so trailing tokens are errors. -/
def ConstReadback : Prop :=
  (∀ nt a tail extra,
    let r := CArg.toTyRef nt a
    CArg.ofTyRef nt (r.length + 1 + extra) (r ++ tail) = some (a, tail)) ∧
  (∀ inv nt nc t tail extra, L3.Declarations inv → L3.Applied inv t → L3.Scoped nt nc t →
    let r := Ty.toTyRef nt t
    Ty.ofTyRef inv nt (r.length + 1 + extra) (r ++ tail) = some (t, tail)) ∧
  (∀ inv nt (r : Modules.TyRef) tail x, Ty.ofTyRef inv 0 (r.length + 1) r = some (x, tail) →
    tail ≠ [] → instanceArgs inv (nt + 1) [r] = none) ∧
  ∀ inv (r : Modules.TyRef) tail a, CArg.ofTyRef 0 (r.length + 1) r = some (a, tail) →
    tail ≠ [] → instanceArgs inv 0 [r] = none

end Kernel
