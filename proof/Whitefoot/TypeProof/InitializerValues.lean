import Whitefoot.TypeProof.Instances

/-! # Constructor occurrences in accepted const values (L3, part 4c)

CONST-2 sees a parsed value with its identifiers renamed. Recover evidence
for every constructor in the original prefix stream, including the values
of list elements and payload fields. -/

namespace Kernel.L3.Resolution
open Modules (Params ModId FileId DeclView DeclRef CVTok CallW)
open SourceRecord

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
  {f : FileId} {d : DeclView} {sc : NameScope} {inv : Inventory}

/-! ## From the module verdict to a successful evaluation -/

private def Evaluates (inv : Inventory) (v : CValue) : Prop :=
  ∃ env t x, evalCV inv env v t = .ok x

private def Missing (name : String) (env : ConstEnv) : Prop :=
  ∀ x ∈ env, x.1 ≠ name

theorem preserveConstEnv {α : Type} {P : ConstEnv → Prop} {xs : List α}
    {step : ConstEnv → α → ConstEnv} {env : ConstEnv}
    (start : P env) (next : ∀ e a, a ∈ xs → P e → P (step e a)) :
    P (xs.foldl step env) := by
  induction xs generalizing env with
  | nil => exact start
  | cons x xs ih =>
    exact ih (next env x List.mem_cons_self start)
      (fun e a h => next e a (List.mem_cons_of_mem _ h))

/-- A name absent from the seed can only be supplied by a successful
evaluation of its own item. In particular an invalid item cannot hide
behind a different declaration. -/
private theorem still_missing {cp : ConstProgram} {c : ConstItem}
    (seed : Missing c.name cp.visible)
    (unique : ∀ a ∈ cp.items, a.name = c.name → a = c)
    (bad : ¬ Evaluates inv c.value) :
    Missing c.name (evalConsts inv cp.visible cp.items) := by
  unfold evalConsts
  apply preserveConstEnv seed
  intro env _ _ absent
  apply preserveConstEnv absent
  intro e a ha old
  split
  · exact old
  split
  · split
    · rename_i x ok
      intro entry he
      rcases List.mem_append.mp he with prev | last
      · exact old entry prev
      · have same := List.mem_singleton.mp last
        subst entry
        intro eq
        have ac := unique a ha eq
        subst a
        exact bad ⟨e,c.ty,x,ok⟩
    · exact old
  · exact old

/-- Even when the dependency passes leave an item missing, the first
fault search checks every missing item in the typed environment. -/
private theorem missing_value {env : ConstEnv} {items : List ConstItem} {c : ConstItem}
    (h : firstFault inv env items = none) (hc : c ∈ items) (absent : Missing c.name env) :
    Evaluates inv c.value := by
  have mem : c ∈ items.filter (fun a => !env.any (·.1 == a.name)) := by
    refine List.mem_filter.mpr ⟨hc, ?_⟩
    cases test : env.any (·.1 == c.name) with
    | false => rfl
    | true =>
      obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp test
      exact (absent x hx (eq_of_beq eq)).elim
  simp only [firstFault, firstFaultItem] at h
  split at h <;> try contradiction
  rename_i empty
  have nilOfHead {α : Type} {xs : List α} (he : xs.head? = none) : xs = [] := by
    cases xs <;> first | rfl | contradiction
  have ok := List.filterMap_eq_nil_iff.mp (nilOfHead empty) c mem
  try dsimp only at ok
  split at ok <;> try contradiction
  rename_i x eq
  exact ⟨_,c.ty,x,eq⟩

private theorem item_value {cp : ConstProgram} {c : ConstItem}
    (accept : judgeConst2 inv cp = .accept)
    (member : c ∈ cp.items) (seed : Missing c.name cp.visible)
    (unique : ∀ a ∈ cp.items, a.name = c.name → a = c) : Evaluates inv c.value := by
  apply Classical.byContradiction
  intro bad
  have absent := still_missing seed unique bad
  have clean : firstFault inv (evalConsts inv cp.visible cp.items) cp.items = none := by
    simp only [judgeConst2] at accept
    split at accept <;> try contradiction
    split at accept <;> try contradiction
    split at accept <;> try contradiction
    split at accept <;> first | contradiction | assumption
  exact bad (missing_value clean member absent)

/-- An accepted module's CONST-2 judgment accepts its const program. -/
theorem const_accept (checks : ModuleReports pr l3 p m) :
    let inv := Inventory.ofProgram pr l3 p
    ∃ writes, judgeConst2 inv (constProgramOf pr l3 p inv m writes) = .accept := by
  have clean := ModuleChecks.constants_nil
    (c := moduleChecks pr l3 p m (Inventory.ofProgram pr l3 p) p.nominals p.unitOrdinal) checks.staged
  simp only [moduleChecks] at clean
  exact ⟨_, constReports_nil.mp clean⟩

theorem inventory_mem (mem : (f,d) ∈ moduleDecls p m) (kind : d.kind ≠ .func) :
    (f,d) ∈ Modules.inventory p m := by
  refine List.mem_filter.mpr ⟨mem, ?_⟩
  have ne : (d.kind != .func) = true := by
    cases hk : d.kind <;> first | rfl | exact (kind hk).elim
  simp [ne]

private def itemOf (sc : NameScope) (v : CValue) : ConstItem :=
  ⟨sc.d.name, elabTy! sc none sc.d.constTy, v⟩

private def readItem (pr : Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (x : FileId × DeclView) : Option ConstItem :=
  let sc := NameScope.of pr l3 p m x.1 x.2
  (cvalueOf sc x.2.cvalue (x.2.cvalue.length + 1)).map fun (v, _) =>
    { name := x.2.name, ty := elabTy! sc none x.2.constTy, value := v }

/-- The identifier renaming never changes an item's own name. -/
private theorem own_item {v : CValue}
    (once : Modules.InventoryOnce p m) (mem : (f,d) ∈ Modules.inventory p m)
    (kind : d.kind = .constDecl)
    (read : cvalueOf (NameScope.of pr l3 p m f d) d.cvalue (d.cvalue.length + 1) = some (v, []))
    (spell : ConstItem → String → String) :
    let cs := (Modules.inventory p m).filter (·.2.kind == .constDecl)
    let items := (cs.filterMap (readItem pr l3 p m)).map fun a =>
      { a with value := a.value.renameIdents (spell a) }
    let own := itemOf (NameScope.of pr l3 p m f d) v
    let c := { own with value := v.renameIdents (spell own) }
    c ∈ items ∧ ∀ a ∈ items, a.name = c.name → a = c := by
  let own := itemOf (NameScope.of pr l3 p m f d) v
  have yes : readItem pr l3 p m (f,d) = some own := by
    simp only [readItem, read, Option.map_some] <;> rfl
  constructor
  · exact List.mem_map.mpr ⟨own,List.mem_filterMap.mpr
      ⟨(f,d),List.mem_filter.mpr ⟨mem,by change (d.kind == .constDecl) = true; rw [kind]; rfl⟩,yes⟩,rfl⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨g,e⟩,he,hit⟩ := List.mem_filterMap.mp hb
    obtain ⟨listed,test⟩ := List.mem_filter.mp he
    have ek : e.kind = .constDecl := by
      change (e.kind == .constDecl) = true at test
      cases hk : e.kind <;> rw [hk] at test <;> first | rfl | contradiction
    intro name
    have nm : e.name = b.name := by
      obtain ⟨⟨x,ts⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      rfl
    have eq := once (g,e) listed (f,d) mem (nm.trans name)
      (by change e.kind.domain = d.kind.domain; rw [ek,kind])
    rw [eq,yes] at hit
    cases hit
    rfl

private theorem foreign_keys (name : String) (ok : constName name = true)
    (found : List (String × String × Except Miss Found)) (other : ModId → ConstEnv) :
    Missing name (found.filterMap fun (_, _, r) =>
      match r with
      | .ok (.target (.decl (.decl n k) _) _) =>
        if n == m then none
        else ((other n).find? (·.1 == k)).map fun (_, t, v) => ((DeclRef.decl n k).text, t, v)
      | _ => none) := by
  have foreign (n : ModId) (k : String) : (DeclRef.decl n k).text ≠ name := by
    have colon : ':' ∈ (DeclRef.decl n k).text.toList := by
      simp [Modules.DeclRef.text, Modules.declarationKey, String.toList_append,
        show (":").toList = [':'] by rfl]
    have noColon : ':' ∉ name.toList := by simpa [constName] using ok
    intro same
    exact noColon (same ▸ colon)
  intro x hx
  obtain ⟨⟨_,_,r⟩,_,eq⟩ := List.mem_filterMap.mp hx
  try dsimp only at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  obtain ⟨⟨_,t,v⟩,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact foreign _ _

private theorem evaluated {v : CValue} (checks : ModuleReports pr l3 p m)
    (once : Modules.InventoryOnce p m) (mem : (f,d) ∈ moduleDecls p m)
    (kind : d.kind = .constDecl) (ok : constName d.name = true)
    (read : cvalueOf (NameScope.of pr l3 p m f d) d.cvalue (d.cvalue.length + 1) = some (v, [])) :
    ∃ rename, Evaluates (Inventory.ofProgram pr l3 p) (v.renameIdents rename) := by
  obtain ⟨writes,accept⟩ := const_accept checks
  have listed := inventory_mem mem (by rw [kind]; decide)
  let cp := constProgramOf pr l3 p (Inventory.ofProgram pr l3 p) m writes
  have seed : Missing d.name cp.visible := by
    simp only [cp, constProgramOf, constProgramWith]
    exact foreign_keys (m := m) _ ok _ (interfaceConstEnv pr l3 p
      (Inventory.ofProgram pr l3 p) (interfaceDepth p))
  obtain ⟨spell, items⟩ : ∃ spell : ConstItem → String → String,
      cp.items = (((Modules.inventory p m).filter (·.2.kind == .constDecl)).filterMap
        (readItem pr l3 p m)).map fun a => { a with value := a.value.renameIdents (spell a) } := by
    simp only [cp, constProgramOf, constProgramWith]
    exact ⟨_,rfl⟩
  obtain ⟨hc, unique⟩ := own_item once listed kind read spell
  rw [← items] at hc unique
  exact ⟨_, item_value accept hc seed unique⟩

/-! ## Successful evaluations descend into every child -/

variable {env : ConstEnv} {vs : List CValue} {xs : List Owned} {rename : String → String}

private def Children (inv : Inventory) (vs : List CValue) (rename : String → String) : Prop :=
  ∀ v ∈ vs, Evaluates inv (v.renameIdents rename)

private theorem list_children {t : Ty}
    (ok : evalList inv env (CValue.renameIdentsList rename vs) t = .ok xs) :
    Children inv vs rename := by
  induction vs generalizing xs with
  | nil => exact fun _ h => by contradiction
  | cons v vs ih =>
    rw [CValue.renameIdentsList, evalList] at ok
    cases h : evalCV inv env (v.renameIdents rename) t <;> rw [h] at ok
    · contradiction
    cases e : evalList inv env (CValue.renameIdentsList rename vs) t <;> rw [e] at ok
    · contradiction
    exact List.forall_mem_cons.mpr ⟨⟨_,_,_,h⟩,ih e⟩

private theorem field_children {ts : List Ty} {fault : CFault}
    (ok : evalFields inv env (CValue.renameIdentsList rename vs) ts fault = .ok xs) :
    Children inv vs rename := by
  induction vs generalizing ts xs with
  | nil => exact fun _ h => by contradiction
  | cons v vs ih =>
    rw [CValue.renameIdentsList] at ok
    cases ts with
    | nil => rw [evalFields] at ok <;> simp_all
    | cons t ts =>
      rw [evalFields] at ok
      cases h : evalCV inv env (v.renameIdents rename) t <;> rw [h] at ok
      · contradiction
      cases e : evalFields inv env (CValue.renameIdentsList rename vs) ts fault <;> rw [e] at ok
      · contradiction
      exact List.forall_mem_cons.mpr ⟨⟨_,_,_,h⟩,ih e⟩

private theorem map_ok {r : Except CFault (List Owned)} {g : List Owned → Owned} {x : Owned}
    (ok : r.map g = .ok x) : ∃ ys, r = .ok ys := by
  cases r with
  | error => contradiction
  | ok ys => exact ⟨ys,rfl⟩

private theorem list_values (h : Evaluates inv ((CValue.list vs).renameIdents rename)) :
    Children inv vs rename := by
  obtain ⟨e,t,x,ok⟩ := h
  rw [CValue.renameIdents, evalCV] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,he⟩ := map_ok ok
  exact list_children he

private theorem construct_values {ty : Ty} {member : Option String} {fields : List String}
    (h : Evaluates inv ((CValue.construct ty member fields vs).renameIdents rename)) :
    Children inv vs rename := by
  obtain ⟨e,t,x,ok⟩ := h
  simp only [CValue.renameIdents, evalCV] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  · split at ok <;> try contradiction
    obtain ⟨_,he⟩ := map_ok ok
    exact field_children he
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨_,he⟩ := map_ok ok
    exact field_children he

/-- No opaque prelude type owns its fields, so none is the type of a struct
construction that evaluates. -/
private theorem opaque_parts {n : String} (named : n ∈ Prelude.opaqueNames) (ts : List Ty) (cs : List CArg)
    (fs : List FnTy) : (rowOf inv (.named (.prelude n) ts cs fs)).parts ≠ .fieldsOwned := by
  simp only [Prelude.opaqueNames, List.mem_cons, List.not_mem_nil, or_false] at named
  repeat' (apply Or.elim named <;> intro named)
  all_goals subst n; cases cs <;> exact fun h => nomatch h

private theorem construct_transparent {n : String} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    {fields : List String}
    (h : Evaluates inv ((CValue.construct (.named (.prelude n) ts cs fs) none fields vs).renameIdents rename)) :
    n ∉ Prelude.opaqueNames := by
  intro named
  obtain ⟨e, t, x, ok⟩ := h
  simp only [CValue.renameIdents, evalCV] at ok
  split at ok
  · contradiction
  · rename_i same
    have beq : Ty.beq (.named (.prelude n) ts cs fs) t = true := by
      cases h : Ty.beq (.named (.prelude n) ts cs fs) t with
      | true => rfl
      | false => exact (same (congrArg not h)).elim
    have eq := (Ty.beq_iff _ _).mp beq
    subst eq
    have no := opaque_parts (inv := inv) named ts cs fs
    split at ok <;> contradiction

/-! ## Reading one prefix and its list of children

For a fixed occurrence, either the reader leaves its token for the
suffix, or the value it reads witnesses the constructor. The induction
tracks the count of values still to read as well as the fuel. -/

/-- The written token selects the actual owner and variant. Every raw
function, at any depth of the written arguments, has a target and a
complete expansion of its children. A struct construction is of no opaque
prelude type. -/
def Head (sc : NameScope) (q : Modules.Path) (args : List Modules.TyW) (member : Option String) : Prop :=
  ∃ id v xs φ, typeCallee sc none q member sc.d.site = .ok (some (.construct id v)) ∧
    (expandArgs sc none sc.d.site args).1 = some xs ∧
    (∀ pt s f n a rest, (pt, s, f, n, a, rest) ∈ rawIn none sc.d.site args.flatten →
      ∃ target qualifier items tail ys, fnArgumentItems n a rest = some (qualifier, items, tail) ∧
        fnArgTarget sc f pt s qualifier = .ok target ∧
        (expandArgs sc pt s items).1 = some ys) ∧
    initializerHead sc q args member = some (.named id (XArg.types xs) (XArg.consts xs) φ, v) ∧
    ∀ n, id = .prelude n → v = none → n ∉ Prelude.opaqueNames

private theorem construction_values {q : Modules.Path} {args : List Modules.TyW}
    {member : Option String} {fields : List String}
    (h : Evaluates inv ((initializerConstruction sc q args member fields vs).renameIdents rename)) :
    Head sc q args member ∧ Children inv vs rename := by
  unfold initializerConstruction at h
  cases he : initializerHead sc q args member with
  | none =>
    rw [he] at h
    obtain ⟨_, _, _, ok⟩ := h
    simp only [CValue.renameIdents, evalCV] at ok
    contradiction
  | some pair =>
    obtain ⟨ty, v⟩ := pair
    rw [he] at h
    refine ⟨?_, construct_values h⟩
    unfold initializerHead at he
    split at he
    · rename_i id variant found
      split at he
      · rename_i resolved
        obtain ⟨xs, hex, more⟩ := Option.bind_eq_some_iff.mp he
        obtain ⟨φ, fns, same⟩ := Option.map_eq_some_iff.mp more
        refine ⟨id, variant, xs, φ, found, hex, ?_, by
          simp only [initializerHead, found, resolved, ↓reduceIte, hex, fns, Option.bind_some,
            Option.map_some], ?_⟩
        rotate_left
        · rintro n rfl rfl
          cases same
          exact construct_transparent h
        intro pt s f n a rest mem
        unfold initializerFunctionsResolved at resolved
        have ok := List.all_eq_true.mp resolved (pt, s, f, n, a, rest) mem
        dsimp only at ok
        cases ht : fnArgumentItems n a rest with
        | none =>
          rw [ht] at ok
          contradiction
        | some x =>
          obtain ⟨qualifier, items, tail⟩ := x
          rw [ht] at ok
          obtain ⟨selected, children⟩ := Bool.and_eq_true_iff.mp ok
          obtain ⟨ys, hy⟩ := Option.isSome_iff_exists.mp children
          cases hr : fnArgTarget sc f pt s qualifier with
          | error miss =>
            rw [hr] at selected
            contradiction
          | ok target => exact ⟨target, qualifier, items, tail, ys, rfl, hr, hy⟩
      · contradiction
    · contradiction

private def Occurs (c : CallW) (ts : List CVTok) : Prop :=
  ∃ fields, CVTok.construct c.callee c.bare c.member fields ∈ ts

private def Reads (sc : NameScope) (inv : Inventory) (c : CallW) (fuel : Nat) : Prop :=
  ∀ (n : Nat) (ts : List CVTok), values (n+1) ts = true → ts.length ≤ fuel →
    ∃ v rest, cvalueOf sc ts fuel = some (v,rest) ∧ values n rest = true ∧ rest.length < ts.length ∧
      ∀ rename, Evaluates inv (v.renameIdents rename) → Occurs c ts →
        Occurs c rest ∨ Head sc c.callee c.bare c.member

private theorem read_children {α : Type} {c : CallW} {fuel : Nat} (read : Reads sc inv c fuel)
    (args : List α) (n : Nat) (ts : List CVTok) (acc : List CValue)
    (shape : values (n + args.length) ts = true) (bound : ts.length ≤ fuel) :
    ∃ vs rest, args.foldl (fun (a : Option (List CValue × List CVTok)) _ =>
        a.bind fun (xs, r) => (cvalueOf sc r fuel).map fun (v, r') => (xs ++ [v], r')) (some (acc,ts))
        = some (acc ++ vs,rest) ∧ values n rest = true ∧ rest.length ≤ ts.length ∧
      ∀ rename, Children inv vs rename → Occurs c ts →
        Occurs c rest ∨ Head sc c.callee c.bare c.member := by
  induction args generalizing ts acc with
  | nil =>
    exact ⟨[],ts,by simp,shape,Nat.le_refl _,fun _ _ o => .inl o⟩
  | cons a args ih =>
    obtain ⟨v,r,hv,hr,lt,first⟩ := read (n + args.length) ts shape bound
    obtain ⟨vs,rest,more,ok,le,later⟩ := ih r (acc ++ [v]) hr (Nat.le_trans (Nat.le_of_lt lt) bound)
    refine ⟨v :: vs,rest,?_,ok,Nat.le_trans le (Nat.le_of_lt lt),?_⟩
    · simp only [List.foldl_cons, Option.bind_some, hv, Option.map_some]
      simpa only [List.append_assoc, List.singleton_append] using more
    · intro rename children occ
      rcases first rename (children v List.mem_cons_self) occ with tail | hit
      · exact later rename (fun x h => children x (List.mem_cons_of_mem _ h)) tail
      · exact .inr hit

private theorem read_value (sc : NameScope) (inv : Inventory) (c : CallW) (fuel : Nat) :
    Reads sc inv c fuel := by
  induction fuel with
  | zero =>
    intro n ts shape bound
    have empty : ts = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,values] at shape
  | succ fuel ih =>
    intro n ts shape bound
    cases ts with
    | nil => simp [values] at shape
    | cons tok ts =>
      have small := Nat.le_of_succ_le_succ bound
      cases tok with
      | list k =>
        simp only [values,Bool.and_eq_true] at shape
        have ok := shape.2
        obtain ⟨vs,rest,read,form,le,next⟩ := read_children ih (List.range k) n ts []
          (by simpa using ok) small
        refine ⟨.list vs,rest,?_,form,Nat.lt_succ_of_le le,?_⟩
        · simp only [cvalueOf,read,List.nil_append,Option.map_some]
        · intro rename h occ
          apply next rename (list_values h)
          obtain ⟨fields,mem⟩ := occ
          exact ⟨fields,(List.mem_cons.mp mem).resolve_left (by intro e; contradiction)⟩
      | construct q args member fields =>
        simp only [values,Bool.and_eq_true] at shape
        obtain ⟨vs,rest,read,form,le,next⟩ := read_children ih fields n ts [] shape.2 small
        refine ⟨initializerConstruction sc q args member fields vs,
          rest,?_,form,Nat.lt_succ_of_le le,?_⟩
        · simp only [cvalueOf,read,List.nil_append,Option.map_some]
        · intro rename h occ
          obtain ⟨head,children⟩ := construction_values h
          obtain ⟨fs,mem⟩ := occ
          rcases List.mem_cons.mp mem with eq | tail
          · cases eq
            exact .inr head
          · exact next rename children ⟨fs,tail⟩
      | _ =>
        all_goals
          simp only [values] at shape
          refine ⟨_,ts,by rw [cvalueOf],?_,Nat.lt_succ_self _,?_⟩
          · first | exact shape | exact (Bool.and_eq_true_iff.mp shape).2 |
              split at shape <;> first | contradiction | exact shape
          · rintro _ _ ⟨fs,mem⟩
            exact .inl ⟨fs,(List.mem_cons.mp mem).resolve_left (by intro e; contradiction)⟩

/-- A stream of one complete `cvalue` reads as one value, with no token
left after it. -/
theorem cvalue_read {ts : List CVTok} (vals : values 1 ts = true) :
    ∃ v, cvalueOf sc ts (ts.length + 1) = some (v, []) := by
  obtain ⟨v,rest,read,tail,_,_⟩ := read_value sc ⟨[]⟩ default (ts.length + 1) 0 ts vals (Nat.le_succ _)
  have empty : rest = [] := by
    first
      | (simpa [values] using tail)
      | (rw [values] at tail; exact List.isEmpty_iff.mp tail)
  subst empty
  exact ⟨v,read⟩

theorem initializer_value {c : CallW} (checks : ModuleReports pr l3 p m)
    (once : Modules.InventoryOnce p m) (mem : (f,d) ∈ moduleDecls p m)
    (hd : shape d = true) (occ : ∃ fields, CVTok.construct c.callee c.bare c.member fields ∈ d.cvalue) :
    Head (NameScope.of pr l3 p m f d) c.callee c.bare c.member := by
  simp only [shape, Bool.and_eq_true, and_assoc] at hd
  have init := hd.2.2.2.2.1
  split at init
  · rename_i test
    have kind : d.kind = .constDecl := by
      cases e : d.kind <;> rw [e] at test <;> first | rfl | contradiction
    obtain ⟨header,vals⟩ := Bool.and_eq_true_iff.mp init
    obtain ⟨v,rest,read,tail,_,next⟩ :=
      read_value (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p) c (d.cvalue.length + 1)
        0 d.cvalue vals (Nat.le_succ _)
    rw [values] at tail
    have empty := List.isEmpty_iff.mp tail
    subst rest
    obtain ⟨rename,h⟩ := evaluated checks once mem kind (Bool.and_eq_true_iff.mp header).1 read
    exact (next rename h occ).resolve_left (by rintro ⟨_,h⟩; contradiction)
  · obtain ⟨_,hit⟩ := occ
    rw [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp init).2] at hit
    contradiction

end Kernel.L3.Resolution
