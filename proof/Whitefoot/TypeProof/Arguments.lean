import Whitefoot.TypeProof.SelectedArguments
import Whitefoot.TypeProof.Subst
import Whitefoot.TypeProof.ArgumentEncoding
import Whitefoot.TypeProof.ArgumentProjection

/-! # Generic argument laws

FN-2 numbers the expanded header in two ways. The number of earlier
parameters of a kind is both its substitution index and its position
in the corresponding column of the actual arguments.
-/

namespace Kernel.L3

private theorem zipped_at {α : Type} {xs : List α} {i : Nat} {x : α}
    (get : xs[i]? = some x) (n : Nat) : (xs.zipIdx n)[i]? = some (x, n + i) := by
  induction xs generalizing i n with
  | nil => simp at get
  | cons y ys ih =>
    cases i with
    | zero => simp at get; subst y; rfl
    | succ i =>
      rw [List.zipIdx_cons, List.getElem?_cons_succ, ih (by simpa using get)]
      congr 2
      omega

private theorem position_at {ks : List Kind} {i : Nat} {k : Kind} (get : ks[i]? = some k) :
    (positions ks)[i]? = some ⟨i, k, (ks.take i).count k⟩ := by
  rw [positions, List.getElem?_map, zipped_at get, Nat.zero_add]
  rfl

private theorem position_info {ks : List Kind} {p : Position} {i : Nat}
    (get : (positions ks)[i]? = some p) :
    p.ordinal = i ∧ ks[i]? = some p.kind ∧ p.index = (ks.take i).count p.kind := by
  have lt : i < ks.length := by simpa [positions] using (List.getElem?_eq_some_iff.mp get).1
  have h := List.getElem?_eq_getElem lt
  rw [position_at h] at get
  cases get
  exact ⟨rfl, h, rfl⟩

private theorem count_lt {ks : List Kind} {k : Kind} {i j : Nat}
    (get : ks[i]? = some k) (lt : i < j) : (ks.take i).count k < (ks.take j).count k := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [List.take_add_one, List.count_append]
    by_cases eq : i = j
    · subst j; simp [get]
    · have := ih (by omega)
      omega

private theorem ordinal_at (ks : List Kind) (i : Nat) (k : Kind) (j : Nat) :
    ordinal? ks k j = some i ↔ (positions ks)[i]? = some ⟨i, k, j⟩ := by
  unfold ordinal?
  cases hit : (positions ks).find? (fun p => p.kind == k && p.index == j) with
  | none =>
    constructor
    · simp
    · intro get
      have := List.find?_eq_none.mp hit _ (List.mem_iff_getElem?.mpr ⟨i, get⟩)
      simp at this
  | some p =>
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
    obtain ⟨ord, at_m, before⟩ := position_info hm
    have test : p.kind = k ∧ p.index = j := by simpa using List.find?_some hit
    rcases p with ⟨o, a, b⟩
    dsimp at ord at_m before test ⊢
    obtain ⟨rfl, rfl⟩ := test
    subst o
    constructor
    · intro eq
      cases eq
      exact hm
    · intro get
      obtain ⟨_, at_i, earlier⟩ := position_info get
      dsimp at at_i earlier
      have mi : m = i := by
        rcases Nat.lt_trichotomy m i with lt | eq | gt
        · have := count_lt at_m lt
          omega
        · exact eq
        · have := count_lt at_i gt
          omega
      rw [mi]

private theorem actual_at {xs : List Argument} {i : Nat} {a : Argument}
    (get : xs[i]? = some a) :
    actual xs a.kind (((xs.map Argument.kind).take i).count a.kind) = some a := by
  unfold actual
  induction xs generalizing i with
  | nil => simp at get
  | cons x xs ih =>
    cases i with
    | zero => simp at get; subst x; simp
    | succ i =>
      have rest := ih (i := i) (by simpa using get)
      by_cases eq : x.kind = a.kind
      · simpa [List.filter_cons, List.count_cons, eq] using rest
      · simpa [List.filter_cons, List.count_cons, eq, Ne.symm eq] using rest

private theorem const_column (xs : List Argument) :
    (constants xs).map Argument.constant = xs.filter (fun x => x.kind == .const) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold constants at *
    cases x <;> simp [Argument.kind, ih]

private theorem formal_at {xs : List Argument} {i : Nat} {a : Argument}
    (get : xs[i]? = some a) :
    substitute xs (.formal a.kind (((xs.map Argument.kind).take i).count a.kind)) = some a := by
  have hit := actual_at get
  cases a with
  | constant c =>
    change actual xs .const (((xs.map Argument.kind).take i).count .const) = some (.constant c) at hit
    rw [actual, ← const_column, List.getElem?_map] at hit
    rw [Argument.kind, Argument.formal, substitute, CArg.subst, List.getD_eq_getElem?_getD]
    cases h : (constants xs)[((xs.map Argument.kind).take i).count .const]? <;> simp [h] at hit
    simp [hit]
  | _ => exact hit

/-- Both numberings agree at each position, and a formal selects precisely
the actual at that position, even if other kinds intervene. -/
theorem numbering (ks : List Kind) : Numbering ks := by
  refine ⟨by simp [positions], fun _ _ h => position_at h, ordinal_at ks, ?_⟩
  rintro xs rfl p mem
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨ord, kind, idx⟩ := position_info get
  rw [List.getElem?_map] at kind
  obtain ⟨a, at_i, same⟩ := Option.map_eq_some_iff.mp kind
  rw [ord, idx, ← same, at_i]
  exact formal_at at_i

/-! ## Written origins -/

private theorem origin_length {α : Type} (gs : List (Nat × Modules.Generic))
    (part : Nat × Modules.Generic → List α)
    (width : ∀ i g, (part (i, g)).length = (part (0, g)).length) :
    (gs.flatMap part).length =
      (gs.flatMap fun (i, g) =>
        (List.range ((Modules.indexed [g]).flatMap part).length).map fun j => (i, j)).length := by
  induction gs with
  | nil => rfl
  | cons h gs ih =>
    obtain ⟨i, g⟩ := h
    have singleton : Modules.indexed [g] = [(0, g)] := rfl
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      singleton, List.flatMap_nil, List.append_nil, width i g, ih]

private theorem zip_projections {α β : Type} {xs : List α} {ys : List β}
    (len : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys := by
  constructor <;> apply List.ext_getElem <;> simp [len, List.getElem_zip]

/-- A group's width depends on the group alone. Its outer ordinal
appears only in generated names. Neither projection loses a suffix. -/
theorem parameter_origins (sc : NameScope) :
    (parameters sc).map Prod.fst = positions (header sc) ∧
    (parameters sc).map Prod.snd = origins sc := by
  apply zip_projections
  simp only [positions, List.length_map, List.length_zipIdx, header, origins, expandParams, paramHeads]
  refine origin_length (Modules.indexed sc.d.header.generics) _ ?_
  intro i g
  dsimp only
  split
  · cases groupScope sc g <;> simp
  · rfl

private theorem distinct_offsets (gs : List (Nat × Modules.Generic))
    (width : Modules.Generic → Nat) (unique : (gs.map Prod.fst).Nodup) :
    (gs.flatMap fun (i, g) => (List.range (width g)).map fun j => (i, j)).Nodup := by
  induction gs with
  | nil => simp
  | cons h gs ih =>
    obtain ⟨i, g⟩ := h
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, ih rest, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).2) List.nodup_range
    · intro x hx y hy eq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨k, b⟩, mem, more⟩ := List.mem_flatMap.mp hy
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp more
      exact fresh (List.mem_map.mpr ⟨(k, b), mem, (Prod.mk.inj eq).1.symm⟩)

theorem origins_nodup (sc : NameScope) : (origins sc).Nodup := by
  apply distinct_offsets _ (fun g => (expandParams sc [g]).length)
  have fst (gs : List Modules.Generic) :
      (Modules.indexed gs).map Prod.fst = List.range gs.length := by
    apply List.ext_getElem <;> simp [Modules.indexed, List.getElem_zip]
  rw [fst]
  exact List.nodup_range

/-! ## Substitution -/

private theorem actual_kind {xs : List Argument} {k : Kind} {j : Nat} {a : Argument}
    (h : actual xs k j = some a) : a.kind = k :=
  beq_iff_eq.mp (List.mem_filter.mp (List.mem_iff_getElem?.mpr ⟨j, h⟩)).2

private theorem type_column (xs : List Argument) :
    (typeParts xs).map some = (xs.filter fun a => a.kind == .ty).map typePart := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [typeParts, typePart, Argument.kind, ih]

private theorem type_at {xs : List Argument} {j : Nat} {b : Argument}
    (hit : actual xs .ty j = some b) :
    typePart b = some ((typeParts xs).getD j (.param j)) := by
  have eq := congrArg (fun ys : List (Option Ty) => ys[j]?) (type_column xs)
  unfold actual at hit
  simp only [List.getElem?_map, hit, Option.map_some] at eq
  rw [List.getD_eq_getElem?_getD]
  cases h : (typeParts xs)[j]? <;> simp [h] at eq
  exact eq.symm

private def constPart : Argument → Option CArg
  | .constant c => some c
  | _ => none

private theorem constants_cons (a : Argument) (xs : List Argument) :
    constants (a :: xs) = (constPart a).toList ++ constants xs := by
  cases a <;> rfl

private theorem no_constant {a : Argument} (h : a.kind ≠ .const) : constPart a = none := by
  cases a <;> first | rfl | exact False.elim (h rfl)

private theorem no_type {a : Argument} (h : a.kind = .fn) : typePart a = none := by
  cases a <;> first | rfl | contradiction

private theorem fn_column (xs : List Argument) :
    (fnParts xs).map some = (xs.filter fun a => a.kind == .fn).map fnPart := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [fnParts, fnPart, Argument.kind, ih]

private theorem fn_at {xs : List Argument} {j : Nat} {b : Argument}
    (hit : actual xs .fn j = some b) :
    fnPart b = some ((fnParts xs).getD j (.param j)) := by
  have eq := congrArg (fun ys : List (Option FnTy) => ys[j]?) (fn_column xs)
  unfold actual at hit
  simp only [List.getElem?_map, hit, Option.map_some] at eq
  rw [List.getD_eq_getElem?_getD]
  cases h : (fnParts xs)[j]? <;> simp [h] at eq
  exact eq.symm

private theorem no_fn {a : Argument} (h : a.kind ≠ .fn) : fnPart a = none := by
  cases a <;> first | rfl | exact False.elim (h rfl)

private theorem list_map_option {α β : Type} (o : Option α) (f : α → β) :
    (o.map f).toList = o.toList.map f := by cases o <;> rfl

/-- The const column is needed inside the nominal case of the type law. -/
private theorem substitute_columns (xs : List Argument) (a : Argument) :
    ∀ b, substitute xs a = some b →
      b.kind = a.kind ∧ typePart b = (typePart a).map (Ty.subst (typeParts xs) (constants xs) (fnParts xs)) ∧
      constPart b = (constPart a).map (CArg.subst (constants xs)) ∧
      fnPart b = (fnPart a).map (FnTy.subst (typeParts xs) (constants xs) (fnParts xs)) := by
  refine @Argument.rec
    (fun a => ∀ b, substitute xs a = some b →
      b.kind = a.kind ∧ typePart b = (typePart a).map (Ty.subst (typeParts xs) (constants xs) (fnParts xs)) ∧
      constPart b = (constPart a).map (CArg.subst (constants xs)) ∧
      fnPart b = (fnPart a).map (FnTy.subst (typeParts xs) (constants xs) (fnParts xs)))
    (fun ys => ∀ zs, substituteList xs ys = some zs →
      typeParts zs = (typeParts ys).map (Ty.subst (typeParts xs) (constants xs) (fnParts xs)) ∧
      constants zs = (constants ys).map (CArg.subst (constants xs)) ∧
      fnParts zs = (fnParts ys).map (FnTy.subst (typeParts xs) (constants xs) (fnParts xs)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro j b h
    rw [substitute] at h
    have k := actual_kind h
    exact ⟨k, type_at h, no_constant (by rw [k]; decide), no_fn (by rw [k]; decide)⟩
  · intro j b h
    rw [substitute] at h
    have k := actual_kind h
    exact ⟨k, no_type k, no_constant (by rw [k]; decide), fn_at h⟩
  · intro c b h; rw [substitute] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro n s b h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro n b h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro b h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro d ys ih b h
    rw [substitute] at h
    obtain ⟨zs, get, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ts, cs, fs⟩ := ih zs get
    exact ⟨rfl, by simp only [typePart, Option.map_some, Ty.subst, substList_eq_map, fnSubstList_eq_map,
      ts, cs, fs], rfl, rfl⟩
  · intro r ys ih b h
    rw [substitute] at h
    obtain ⟨zs, get, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ts, cs, fs⟩ := ih zs get
    exact ⟨rfl, rfl, rfl, by simp only [fnPart, Option.map_some, FnTy.subst, substList_eq_map,
      fnSubstList_eq_map, ts, cs, fs]⟩
  · intro zs h; rw [substituteList] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · intro x ys head tail bs h
    obtain ⟨b, zs, hb, hz, rfl⟩ := subst_cons h
    obtain ⟨_, ht, hc, hf⟩ := head b hb
    obtain ⟨ts, cs, fs⟩ := tail zs hz
    simp only [typeParts, fnParts, constants_cons, ht, hc, hf, list_map_option, ts, cs, fs, List.map_append, and_self]

theorem substitution (xs : List Argument) (a b : Argument) (h : substitute xs a = some b) :
    b.kind = a.kind ∧ typePart b = (typePart a).map (Ty.subst (typeParts xs) (constants xs) (fnParts xs)) := by
  obtain ⟨k, t, _⟩ := substitute_columns xs a b h
  exact ⟨k, t⟩

/-! ## Nominal arity -/

theorem runtime_capacity (d : DeclId) : hasRuntimeCapacity d = true ↔ RuntimeForm d := by
  unfold hasRuntimeCapacity RuntimeForm
  cases namedRow d [] <;> cases namedRow d [.lit 0] <;> simp

theorem instantiation_arity (inv : Inventory) (ctx : List Bound) (site : Modules.Site)
    (d : DeclId) (ts : List Ty) (cs : List CArg) (fs : List FnTy) (decl : Decl)
    (found : inv.find? d = some decl)
    (pass : instantiationFaults inv ctx site (.named d ts cs fs) = []) :
    ts.length = decl.tparams.length ∧ (cs.length = decl.cparams ∨ (cs = [] ∧ RuntimeForm d)) ∧
      fs.length = decl.fparams := by
  rw [instantiationFaults] at pass
  simp only [found, List.append_eq_nil_iff] at pass
  split at pass
  · simp at pass
  · rename_i counts
    have ht : ts.length = decl.tparams.length := by
      apply Classical.byContradiction
      intro ne
      exact counts (by simp [Ne.symm ne])
    have hf : fs.length = decl.fparams := by
      apply Classical.byContradiction
      intro ne
      exact counts (by simp [ne])
    refine ⟨ht, ?_, hf⟩
    by_cases hc : cs.length = decl.cparams
    · exact .inl hc
    · right
      apply Classical.byContradiction
      intro bad
      have no : (cs.isEmpty && hasRuntimeCapacity d) = false := by
        cases h : cs.isEmpty with
        | false => rfl
        | true =>
          cases cap : hasRuntimeCapacity d with
          | false => rfl
          | true => exact (bad ⟨by simpa using h, (runtime_capacity d).mp cap⟩).elim
      exact counts (by simp [hc, no])

/-! ## The concrete witness -/

/-- The checker agrees with every derivation on the full order of
kinds and on both columns used by nominal types. -/
theorem argument_projection (sc : NameScope) (pt : Point) (site : Modules.Site)
    (ws : List Modules.TyW) (xs : List Argument) (h : Expands sc pt site ws xs) :
    ∃ expanded, expandArgs sc pt site ws = (some expanded, []) ∧
    XArg.types expanded = typeParts xs ∧ XArg.consts expanded = constants xs ∧
    expanded.map XArg.kind = xs.map fun a => a.kind.text := by
  obtain ⟨as, read, types, consts, kinds⟩ := ExpansionMemo.projects h
  exact ⟨as, read, types, consts, kinds⟩

/-- The actual instance key used by the model satisfies all seven laws. -/
theorem encoding_faithful : EncodingFaithful encoding := by
  refine ⟨?_, fun _ => rfl, ?_, fun _ _ _ _ _ _ => expands_functional, argument_projection,
    fun i _ => encoded_functions i.args, fun _ _ decls closed app =>
      ⟨key_readback decls closed (fun t h => app t (key_mem h)), functions_readback decls closed app⟩⟩
  · intro r
    simp [encoding, root, keyTys, typeParts, constants, encodeFns]
  · intro inv i j decls _ order ci cj ai aj
    exact encoding_identity decls i j order ci cj ai aj

end Kernel.L3

namespace Kernel

/-! ## The laws as `ExpandedArguments` states them -/

theorem argumentNumbering : ArgumentNumbering := L3.numbering

theorem parameterOrigins : ParameterOrigins := L3.parameter_origins

theorem argumentSubstitution : ArgumentSubstitution := L3.substitution

theorem instantiationArity : InstantiationArity := L3.instantiation_arity

theorem argumentEncoding : ArgumentEncoding := ⟨L3.encoding, L3.encoding_faithful⟩


namespace L3

theorem substituteList_kinds {xs : List Argument} :
    ∀ {zs zs' : List Argument}, substituteList xs zs = some zs' →
      zs'.map Argument.kind = zs.map Argument.kind
  | [], zs', h => by cases h; rfl
  | w :: ws, zs', h => by
    cases hw : substitute xs w with
    | none => simp [substituteList, hw] at h
    | some b =>
      cases hws : substituteList xs ws with
      | none => simp [substituteList, hw, hws] at h
      | some rest =>
        simp [substituteList, hw, hws] at h
        subst h
        simp only [List.map_cons, (argumentSubstitution xs w b hw).1, substituteList_kinds hws]

namespace RootArguments

theorem formal_exists {ks : List Kind} {xs : List Argument}
    (kinds : xs.map Argument.kind = ks) (k : Kind) (j : Nat) (pos : (ordinal? ks k j).isSome = true) :
    ∃ b, substitute xs (.formal k j) = some b := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp pos
  have num := argumentNumbering ks
  have index := (num.2.2.1 i k j).mp hi
  have bound := (List.getElem?_eq_some_iff.mp index).1
  rw [num.1, ← kinds, List.length_map] at bound
  exact ⟨xs[i], (num.2.2.2 xs kinds _ (List.mem_of_getElem? index)).trans (List.getElem?_eq_getElem bound)⟩

/-- An argument projectable at a declaration has a substitution at every
argument list of that declaration's header. -/
theorem substitute_exists {sc : NameScope} {xs : List Argument}
    (kinds : xs.map Argument.kind = header sc) {a : Argument} (proj : Projectable sc a) :
    ∃ b, substitute xs a = some b := by
  refine @Argument.rec
    (fun x => Projectable sc x → ∃ b, substitute xs x = some b)
    (fun ys => (∀ x ∈ ys, Projectable sc x) → ∃ zs, substituteList xs ys = some zs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a proj
  · intro j h
    exact formal_exists kinds .ty j (h _ (.self _))
  · intro j h
    exact formal_exists kinds .fn j (h _ (.self _))
  · exact fun _ _ => ⟨_, rfl⟩
  · exact fun _ _ _ => ⟨_, rfl⟩
  · exact fun _ _ => ⟨_, rfl⟩
  · exact fun _ => ⟨_, rfl⟩
  · intro i ys ih full
    obtain ⟨zs, eq⟩ := ih fun x hx b hb => full b (.nominal _ _ _ _ hx hb)
    exact ⟨.nominal i zs, by simp [substitute, eq]⟩
  · intro r ys ih full
    obtain ⟨zs, eq⟩ := ih fun x hx b hb => full b (.function _ _ _ _ hx hb)
    exact ⟨.function r zs, by simp [substitute, eq]⟩
  · exact fun _ => ⟨[], rfl⟩
  · intro x ys head tail full
    rw [List.forall_mem_cons] at full
    obtain ⟨b, hb⟩ := head full.1
    obtain ⟨zs, hz⟩ := tail full.2
    exact ⟨b :: zs, by simp [substituteList, hb, hz]⟩

end RootArguments

end L3

end Kernel
