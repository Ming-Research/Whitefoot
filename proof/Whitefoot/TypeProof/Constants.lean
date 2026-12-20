import Whitefoot.TypeProof.Interface
import Whitefoot.TypeProof.InitializerValues
import Whitefoot.TypeProof.ScopeTypes
import Whitefoot.OpProof.Values
import Whitefoot.SyntaxProof.FloatLeast

/-! # Types of evaluated constants (CONST-2)

Evaluation only extends its environment with successful results. The
interface traversal supplies that invariant for the seed, even at a depth
where some dependencies have no value yet. -/

namespace Kernel
open L3

namespace ConstTyping

variable {inv : Inventory} {env : ConstEnv} {t : Ty} {v : Owned}

def Typed (inv : Inventory) (env : ConstEnv) : Prop :=
  ∀ x ∈ env, HasType inv x.2.1 x.2.2

/-- An identifier returns the stored value unchanged. Its type comparison
uses the recursive Boolean equality on the whole type. -/
private theorem sameType (a b : Ty) : (a == b) = true → a = b := by
  change a.beq b = true → _
  induction a using tyInduction generalizing b with
  | named id ts cs ih =>
    cases b <;> simp only [Ty.beq, Bool.false_eq_true, false_implies]
    rename_i id' us ds
    simp only [Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨rfl, eq⟩, rfl⟩
    suffices ts = us by rw [this]
    induction ts generalizing us with
    | nil => cases us <;> simp_all [Ty.beqList]
    | cons x xs rest =>
      cases us with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨first, tail⟩ := Bool.and_eq_true_iff.mp eq
        rw [ih x List.mem_cons_self y first,
          rest (fun z hz => ih z (List.mem_cons_of_mem _ hz)) ys tail]
  | run p e ih =>
    cases b <;> simp [Ty.beq]
    exact fun hp h => ⟨hp, ih _ h⟩
  | _ => cases b <;> simp [Ty.beq]

/-! ## Floating-point literals -/

private theorem format {bits : Nat} (ok : Applied inv (.float bits)) :
    bits = 32 ∨ bits = 64 := by
  have prim : primTy (Ty.float bits).text = some (.float bits) :=
    ok.2.1 (.float bits) List.mem_cons_self
  unfold primTy at prim
  obtain ⟨row, get, result⟩ := Option.bind_eq_some_iff.mp prim
  have mem := List.mem_of_find?_eq_some get
  simp only [primitiveTable, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases result <;> simp

private theorem decimalDen (n : Nat) (e : Int) : 0 < (Ratio.ofDecimal n e).den := by
  unfold Ratio.ofDecimal
  split
  · exact Nat.zero_lt_one
  · exact Nat.pow_pos (by decide : 0 < 10)

private theorem literal {s : String} {f : FloatFmt} {neg : Bool} {whole frac : List Char}
    {exp : Option (Bool × List Char)} (fmt : floatFormat? s = some f)
    (ok : floatLiteralValue? (.float neg whole frac exp s) = some v) : HasType inv f.ty v := by
  rw [floatLiteralValue?, fmt] at ok
  split at ok <;> try contradiction
  · rename_i same _
    cases same
    cases ok
    exact Values.hasType_float inv (Values.zeroBits_lt _ _)
  · rename_i same denoted
    cases same
    cases ok
    simp only [floatDenotes, fmt] at denoted
    split at denoted
    · cases denoted
    obtain ⟨b, rounded, eq⟩ := Option.map_eq_some_iff.mp denoted
    cases eq
    apply Values.hasType_float inv
    apply Values.finBits_lt
    exact Values.roundBinary_m_lt (decimalDen _ _) rounded

private theorem floatValue (text s : String) (f : FloatFmt) (fmt : floatFormat? s = some f)
    (ok : (numericShape (text ++ "_" ++ s)).bind floatLiteralValue? = some v) :
    HasType inv f.ty v := by
  have spelling : text ++ "_" ++ s = charsText (text.toList ++ '_' :: s.toList) := by
    apply String.toList_injective
    rw [FloatLeast.text_chars, String.toList_append, String.toList_append, List.append_assoc]
    rfl
  rw [spelling, FloatLeast.shape_body fmt] at ok
  obtain ⟨shape, h, val⟩ := Option.bind_eq_some_iff.mp ok
  unfold FloatLeast.signedBody at h
  split at h <;> simp only [FloatLeast.body] at h <;> split at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact literal fmt val

/-! ## Arrays and constructors -/

private theorem arrayHead (inv : Inventory) (id : DeclId) (ts : List Ty) (n : Nat)
    (h : (rowOf inv (.named id ts [.lit n])).measures = [.lenConstant]) :
    id = .prelude "Array" := by
  rw [rowOf] at h
  split at h
  · rename_i r found
    unfold namedRow at found
    split at found <;> (try split at found) <;> cases found <;> first | rfl | contradiction
  · split at h <;> try contradiction
    unfold classRow at h
    repeat' first | contradiction | split at h

private theorem arrayType {e : Ty} {n : Nat} (program : ProgramInventory inv)
    (app : Applied inv t) (row : (rowOf inv t).measures = [.lenConstant])
    (elem : elementType inv t = some e) (cap : constCapacityOf t = some n) :
    t = .named (.prelude "Array") [e] [.lit n] ∧ Applied inv e := by
  cases t <;> try contradiction
  rename_i id ts cs
  change constCapacity cs = some n at cap
  unfold constCapacity at cap
  split at cap <;> try contradiction
  cases cap
  have head := arrayHead _ _ _ _ row
  subst id
  obtain ⟨⟨d, found, arity, _⟩, args⟩ := applied_named.mp app
  have one : (inv.find? (.prelude "Array")).map (·.tparams.length) = some 1 := by
    obtain ⟨_, decls⟩ := program
    unfold Inventory.find?
    rw [decls]
    rfl
  rw [found] at one
  have len : ts.length = 1 := arity.trans (Option.some.inj one)
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp len
  change some u = some e at elem
  cases elem
  exact ⟨rfl, args _ List.mem_cons_self⟩

private theorem bytes (bs : List UInt8) :
    PartsTyped inv (List.replicate bs.length (.int 8 false))
      (Parts.ofList ((bs.map fun b => Owned.int 8 false b.toNat).map some)) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .cons _ _ _ _ (.int _ _ _ (by
      have bound := b.toNat_lt
      simp [inRange]
      omega)) ih

/-- The tag and the payload declaration come from the same first match. -/
private theorem tagAt {vs : List Variant} {name : String} {i : Nat} {a : Variant}
    (idx : variantIndex vs name = some i) (get : vs.find? (·.name == name) = some a) :
    vs[i]? = some a := by
  unfold variantIndex at idx
  induction vs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases hx : x.name == name with
    | true =>
      simp [List.findIdx?_cons, hx] at idx get
      subst i a
      rfl
    | false =>
      simp only [List.findIdx?_cons, List.find?_cons, hx, Bool.false_eq_true, ↓reduceIte] at idx get
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp idx
      exact ih hj get

private theorem fieldTypes {id ts cs d} (decls : Declarations inv)
    (app : Applied inv (.named id ts cs)) (found : inv.find? id = some d)
    {fs : List Field} (mem : ∀ f ∈ fs, f ∈ d.allFields) :
    ∀ u ∈ fs.map (fun f => f.ty.subst ts cs), Applied inv u := by
  intro u hu
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
  exact (decls.2.2.2 _ _ (find_mem found) f (mem f hf)).1.subst (applied_named.mp app).2 cs

/-! ## The three mutually recursive evaluations -/

private def Sound (inv : Inventory) (env : ConstEnv) (c : CValue) : Prop :=
  ∀ t v, Applied inv t → evalCV inv env c t = .ok v → HasType inv t v

private theorem elements {cs : List CValue} {vs : List Owned} (ih : ∀ c ∈ cs, Sound inv env c)
    (app : Applied inv t) (ok : evalList inv env cs t = .ok vs) :
    vs.length = cs.length ∧
    PartsTyped inv (List.replicate vs.length t) (Parts.ofList (vs.map some)) := by
  induction cs generalizing vs with
  | nil =>
    rw [evalList] at ok
    cases ok
    exact ⟨rfl, .nil⟩
  | cons c cs rest =>
    rw [evalList] at ok
    cases head : evalCV inv env c t <;> rw [head] at ok <;> try contradiction
    cases tail : evalList inv env cs t <;> rw [tail] at ok <;> try contradiction
    cases ok
    obtain ⟨hc, hcs⟩ := List.forall_mem_cons.mp ih
    obtain ⟨len, typed⟩ := rest hcs tail
    rw [List.length_cons, List.replicate_succ]
    exact ⟨congrArg Nat.succ len, .cons _ _ _ _ (hc _ _ app head) typed⟩

private theorem fields {cs : List CValue} {ts : List Ty} {vs : List Owned} {fault : CFault}
    (ih : ∀ c ∈ cs, Sound inv env c) (app : ∀ t ∈ ts, Applied inv t)
    (ok : evalFields inv env cs ts fault = .ok vs) :
    PartsTyped inv ts (Parts.ofList (vs.map some)) := by
  induction cs generalizing ts vs with
  | nil =>
    cases ts <;> rw [evalFields] at ok <;> cases ok
    exact .nil
  | cons c cs rest =>
    cases ts with
    | nil => simp [evalFields] at ok
    | cons t ts =>
      rw [evalFields] at ok
      cases head : evalCV inv env c t <;> rw [head] at ok <;> try contradiction
      cases tail : evalFields inv env cs ts fault <;> rw [tail] at ok <;> try contradiction
      cases ok
      obtain ⟨hc, hcs⟩ := List.forall_mem_cons.mp ih
      obtain ⟨ht, hts⟩ := List.forall_mem_cons.mp app
      exact .cons _ _ _ _ (hc _ _ ht head) (rest hcs hts tail)

private theorem mapped {xs : Except CFault (List Owned)} {g : List Owned → Owned}
    (ok : xs.map g = .ok v) : ∃ vs, xs = .ok vs ∧ v = g vs := by
  cases xs with
  | error => contradiction
  | ok vs => cases ok; exact ⟨vs, rfl, rfl⟩

private theorem eval (decls : Declarations inv) (seed : Typed inv env) (c : CValue) :
    Sound inv env c := by
  refine @CValue.rec (Sound inv env) (fun cs => ∀ x ∈ cs, Sound inv env x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c
  · intro n suffix t v _ ok
    cases t <;> rw [evalCV] at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i h
    cases ok
    exact .int _ _ _ (Bool.and_eq_true_iff.mp h).2
  · intro text bits t v app ok
    cases t <;> rw [evalCV] at ok <;> try contradiction
    rename_i width
    split at ok <;> try contradiction
    rename_i x val
    split at ok <;> try contradiction
    rename_i same
    cases ok
    obtain rfl := beq_iff_eq.mp same
    rcases format app with rfl | rfl
    · apply floatValue text "f32" .f32 rfl
      rwa [show s!"{text}_f{32}" = text ++ "_" ++ "f32" by
        apply String.toList_injective
        simp only [String.toList_append, List.append_assoc]
        rfl] at val
    · apply floatValue text "f64" .f64 rfl
      rwa [show s!"{text}_f{64}" = text ++ "_" ++ "f64" by
        apply String.toList_injective
        simp only [String.toList_append, List.append_assoc]
        rfl] at val
  · intro t v _ ok
    cases t <;> rw [evalCV] at ok <;> cases ok
    exact .unit
  · intro text t v app ok
    simp only [evalCV] at ok
    split at ok <;> try contradiction
    rename_i n row elem cap
    split at ok <;> try contradiction
    rename_i len
    cases ok
    obtain ⟨rfl, _⟩ := arrayType decls.1 app row elem cap
    have size : (stringBytes text).length = n := beq_iff_eq.mp len
    rw [← size]
    apply HasType.array
    simpa only [stringBytes, List.length_map] using (bytes (inv := inv) text.toUTF8.toList)
  · intro name t v _ ok
    rw [evalCV] at ok
    split at ok <;> try contradiction
    rename_i key ty x get
    split at ok <;> try contradiction
    rename_i h
    cases ok
    obtain rfl := sameType ty t (Bool.and_eq_true_iff.mp h).2
    exact seed _ (List.mem_of_find?_eq_some get)
  · intro items ih t v app ok
    rw [evalCV] at ok
    split at ok <;> try contradiction
    rename_i e n row elem cap
    split at ok <;> try contradiction
    rename_i len
    obtain ⟨vs, done, rfl⟩ := mapped ok
    obtain ⟨rfl, valid⟩ := arrayType decls.1 app row elem cap
    obtain ⟨size, typed⟩ := elements ih valid done
    have total : vs.length = n := size.trans (beq_iff_eq.mp len)
    rw [← total]
    exact .array _ _ _ typed
  · intro names values _ t v _ ok
    simp [evalCV] at ok
  · intro ty variant names values ih t v app ok
    simp only [evalCV] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · rename_i decl id ts cs _ _ found
      split at ok <;> try contradiction
      obtain ⟨vs, done, rfl⟩ := mapped ok
      apply HasType.struct_ id ts cs decl _ found (by assumption)
      exact fields ih (fieldTypes decls app found (fun _ h => List.mem_append_left _ h)) done
    · rename_i decl id ts cs name _ _ found
      split at ok <;> try contradiction
      rename_i tag a idx get
      split at ok <;> try contradiction
      obtain ⟨vs, done, rfl⟩ := mapped ok
      apply HasType.enum_ id ts cs decl tag a _ found (by assumption) (tagAt idx get)
      refine fields ih (fieldTypes decls app found ?_) done
      intro f hf
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a, List.mem_of_find?_eq_some get, hf⟩)
  · intro x h
    contradiction
  · intro x xs first rest
    exact List.forall_mem_cons.mpr ⟨first, rest⟩

theorem evaluate (decls : Declarations inv) (seed : Typed inv env) {items : List ConstItem}
    (valid : ∀ c ∈ items, Applied inv c.ty) : Typed inv (evalConsts inv env items) := by
  unfold evalConsts
  apply Resolution.preserveConstEnv seed
  intro e _ _ start
  apply Resolution.preserveConstEnv start
  intro current c hc typed
  split
  · exact typed
  split
  · split
    · rename_i v ok
      intro x hx
      rcases List.mem_append.mp hx with prev | last
      · exact typed _ prev
      · obtain rfl := List.mem_singleton.mp last
        exact eval decls typed c.value _ _ (valid c hc) ok
    · exact typed
  · exact typed

end ConstTyping

theorem constEvalTyped : ConstEvalTyped := by
  intro inv seed items name t v decls valid typed mem
  exact ConstTyping.evaluate decls typed valid _ mem

namespace ConstTyping

open Modules (ModId FileId DeclView Params)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {f : FileId} {d : DeclView}

/-- Inventory membership gives both the source record and the local check.
The inventory stage concatenates the reports for exactly these declarations. -/
private theorem checked (formed : L3.Formed pr l3 p) (hm : m ∈ p.unitModules)
    (mem : (f, d) ∈ Modules.inventory p m) :
    CheckedScope (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p) := by
  have clear := (formed.arguments m hm).1
  refine ⟨hm, (List.mem_filter.mp mem).1, rfl, ?_, clear, rfl⟩
  have localChecks := (List.append_eq_nil_iff.mp clear).2
  exact List.flatMap_eq_nil_iff.mp localChecks d (List.mem_map.mpr ⟨(f, d), mem, rfl⟩)

/-- A successful initializer lookup, including through an alias, can
only draw a foreign value from a module in the bound unit. -/
private theorem selected (hm : m ∈ p.unitModules) (mem : (f, d) ∈ Modules.inventory p m)
    {n k x target cls}
    (get : lookup (NameScope.of pr l3 p m f d) (cvalueIdentUse x d.site) =
      .ok (.target (.decl (.decl n k) target) cls)) : n ∈ p.unitModules := by
  cases hu : Modules.boundUnit p with
  | reject | input => simp [Modules.Program.unitModules, hu] at hm
  | ok u =>
    simp only [Modules.Program.unitModules, hu] at hm ⊢
    obtain ⟨g, hg, hmap⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp hmap
    cases eq
    have source : Selection.InUnit u (NameScope.of pr l3 p m f d) := ⟨hu, hm, hg, ha⟩
    exact source.look (.inl rfl) get

private theorem program (ea : ExpandedArguments) (unique : LookupUnique) (lr : LookupByRoleOnly)
    (formed : L3.Formed pr l3 p) (hm : m ∈ p.unitModules) {ds : List (FileId × DeclView)}
    (sub : ∀ x ∈ ds, x ∈ Modules.inventory p m) {other : ModId → ConstEnv}
    (typed : ∀ n ∈ p.unitModules, Typed (Inventory.ofProgram pr l3 p) (other n)) :
    let cp := constProgramWith pr l3 p m ds other
    Typed (Inventory.ofProgram pr l3 p) cp.visible ∧
      ∀ c ∈ cp.items, Applied (Inventory.ofProgram pr l3 p) c.ty := by
  intro cp
  constructor
  · intro entry mem
    obtain ⟨⟨owner, x, r⟩, origin, value⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨file, decl⟩, listed, reads⟩ := List.mem_flatMap.mp origin
    obtain ⟨name, _, eq⟩ := List.mem_map.mp reads
    cases eq
    dsimp only at value
    split at value <;> try contradiction
    rename_i n k target cls get
    split at value <;> try contradiction
    obtain ⟨⟨key, t, v⟩, found, rfl⟩ := Option.map_eq_some_iff.mp value
    have home := selected hm (sub _ (List.mem_filter.mp listed).1) get
    exact typed n home (key, t, v) (List.mem_of_find?_eq_some found)
  · intro c mem
    obtain ⟨item, generated, rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨file, decl⟩, listed, value⟩ := List.mem_filterMap.mp generated
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp value
    have scope := checked formed hm (sub _ (List.mem_filter.mp listed).1)
    exact Scope.constantApplied ea unique lr scope formed

theorem interfaces (ea : ExpandedArguments) (unique : LookupUnique) (lr : LookupByRoleOnly)
    (formed : L3.Formed pr l3 p) (depth : Nat) :
    ∀ m ∈ p.unitModules, Typed (Inventory.ofProgram pr l3 p)
      (interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) depth m) := by
  induction depth with
  | zero => intro m _ x h; contradiction
  | succ depth ih =>
    intro m hm
    have sub : ∀ x ∈ interfaceDecls p m, x ∈ Modules.inventory p m :=
      fun _ hx => (List.mem_filter.mp hx).1
    obtain ⟨seed, valid⟩ := program ea unique lr formed hm sub ih
    exact evaluate formed.declarations seed valid

end ConstTyping

theorem interfaceConstantsTyped_of (ea : ExpandedArguments) (unique : LookupUnique)
    (lr : LookupByRoleOnly) (verdicts : ModuleVerdictSources) : InterfaceConstantsTyped := by
  intro pr l3 sel p u passed inv m hm
  have formed := (verdicts pr l3 sel p u passed).1
  have typed := ConstTyping.interfaces ea unique lr formed (p.records.length + 1)
  refine ⟨typed m hm, ?_⟩
  intro writes
  exact ConstTyping.program ea unique lr formed hm (ds := Modules.inventory p m) (fun _ h => h) typed

end Kernel
