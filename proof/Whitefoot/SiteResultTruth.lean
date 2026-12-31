module

public import Whitefoot.SiteFactForms
public import Whitefoot.QuotientRows
public import Whitefoot.OperandTypes
public import Whitefoot.SafetyProof.MemberIntervals
public import Whitefoot.ChapterSettingProof.Values
public import Whitefoot.ChapterSettingProof.Rows
public import Whitefoot.StateReadingProof

/-! # The result facts of an operation hold where it was performed [OP-17]

The operation table proves its facts at one application, over the names r, a
and b. A site records them over its own terms, in the state its ordinary act
left. The terms have the types and values of that application there, given the
values of the operands before the act and of the result after it. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Growing StateProof.ValueActs QuotientProof OperationFacts L3

variable {src : Source}

/-! ## Values of the types a row takes and gives -/

/-- A site's inventory finds the declarations of the prelude. -/
theorem site_prelude (src : Source) {n : String} {decl : Decl}
    (h : Prelude.decls.find? (fun x => x.1 == DeclId.prelude n) = some (DeclId.prelude n, decl)) :
    (siteInput src).inv.find? (.prelude n) = some decl := by
  change (SiteTypes.read src).inv.find? (.prelude n) = some decl
  unfold SiteTypes.read
  split
  · exact Inventory.of_find?_prelude [] h
  · exact (congrArg (Option.map (·.2)) (find?_append_of_some _ _ (find?_append_of_some _ _ h))).trans rfl

theorem numeric_typed {t : Ty} (h : Numeric t) {w : Owned} (typed : (siteInput src).typed w (.owned t) = true) :
    HasType (Inventory.of []) t w := by
  obtain ⟨n, hn⟩ := h
  have eq := Values.NumTy.ofTy?_ty hn
  subst eq
  cases n with
  | int i =>
    have typed : (siteInput src).typed w (.owned (.int i.bits i.signed)) = true := typed
    obtain ⟨z, rfl⟩ := ChapterInput.typed_integer typed
    have fit : ((Ty.int i.bits i.signed == Ty.int i.bits i.signed) && inRange i.bits i.signed z) = true :=
      ChapterInput.proper_of_typed typed
    exact .int _ _ z (Bool.and_eq_true_iff.mp fit).2
  | float f =>
    have typed : (siteInput src).typed w (.owned (.float f.width)) = true := typed
    cases w with
    | float b x =>
      have fit : ((Ty.float f.width == Ty.float b) && (FloatFmt.ofWidth? b).any fun g => isFloatValue g x) = true :=
        ChapterInput.proper_of_typed typed
      obtain ⟨same, value⟩ := Bool.and_eq_true_iff.mp fit
      have same : (f.width == b) = true := same
      obtain rfl := eq_of_beq same
      have own : FloatFmt.ofWidth? f.width = some f := by cases f <;> rfl
      rw [own] at value
      exact .float f _ x rfl value
    | int b s z => cases ChapterInput.int_type typed
    | handle o =>
      have bad : ((rowOf (siteInput src).inv (.float f.width)).release == .handle) = true := typed
      have release : (rowOf (siteInput src).inv (.float f.width)).release = .no := by
        unfold rowOf
        split <;> first | contradiction | rfl
      rw [release] at bad
      cases bad
    | _ => exact (Bool.false_ne_true typed).elim

private theorem int_mem {t : Ty} {i : IntTy} {z : Int} (h : HasType (Inventory.of []) t (i.val z)) :
    i.mem z = true := by
  have h : HasType (Inventory.of []) t (.int i.bits i.signed z) := h
  cases h with
  | int _ _ _ range => exact (inRange_iff i z).mp range

/-- An integer operand of a numeric type is within the interval the table
reads where the state gives none. -/
private theorem widest {t : Ty} (numeric : Numeric t) {b : Nat} {s : Bool} {z : Int}
    (h : HasType (Inventory.of []) t (.int b s z)) :
    (⟨-(2 ^ 127 : Int), (2 ^ 127 : Int) - 1⟩ : Itv).mem z = true := by
  obtain rfl := HasType.int_ty h
  obtain ⟨n, hn⟩ := numeric
  have hn : (IntTy.ofShape? b s).map NumTy.int = some n := hn
  obtain ⟨i, shape, _⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨rfl, rfl⟩ := IntTy.ofShape?_some shape
  obtain ⟨low, high⟩ := IntTy.mem_iff.mp (int_mem (i := i) h)
  have l : -(2 ^ 127 : Int) ≤ i.lo := by cases i <;> decide +kernel
  have u : i.hi ≤ (2 ^ 127 : Int) - 1 := by cases i <;> decide +kernel
  exact Itv.mem_iff.mpr ⟨Int.le_trans l low, Int.le_trans high u⟩

private theorem variant_parts {inv : Inventory} {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    {decl : Decl} {z : Owned} (row : namedRow d cs = none) (found : inv.find? d = some decl)
    (kind : decl.kind = .enum) (h : HasType inv (.named d ts cs fs) z) {k : Nat} (tag : z.tag? = some k) :
    ∃ ps variant, z = .agg false k ps ∧ (decl.variantsByTag d)[k]? = some variant ∧
      PartsTyped inv (variant.fields.map fun f => f.ty.subst ts cs fs) ps := by
  have parts : (rowOf inv (.named d ts cs fs)).parts = .payloadFieldsOwned := rowOf_enum row found kind
  cases h with
  | struct_ _ _ _ _ _ _ _ is _ =>
    rw [parts] at is
    cases is
  | fieldless _ _ _ _ is _ =>
    rw [parts] at is
    cases is
  | enum_ _ _ _ _ decl' tag' variant ps found' _ held typed =>
    rw [found] at found'
    cases found'
    have same : tag' = k := Option.some.inj tag
    subst same
    exact ⟨ps, variant, rfl, held, typed⟩
  | array _ _ _ _ => simp [namedRow] at row
  | box _ _ _ => simp [namedRow] at row
  | handle _ _ _ => cases tag

/-- The first variant of a `Result` holds one value, of its first type. -/
private theorem ok_of_tag {T E : Ty} {z : Owned} (h : HasType (Inventory.of []) (Ty.result T E) z)
    (tag : z.tag? = some 0) : ∃ y, z = okValue y ∧ HasType (Inventory.of []) T y := by
  have h : HasType (Inventory.of []) (.named (.prelude "Result") [T, E] [] []) z := h
  obtain ⟨ps, variant, rfl, held, typed⟩ := variant_parts Values.namedRow_result
    (Inventory.of_find?_prelude [] Values.prelude_result) rfl h tag
  have held : some ({ name := "Ok", fields := [{ name := "value", ty := Ty.param 0 }] } : Variant) =
      some variant := held
  cases held
  have typed : PartsTyped (Inventory.of []) [T] ps := typed
  cases typed with
  | cons _ _ y rest value tail =>
    cases tail
    exact ⟨y, rfl, value⟩

private theorem ok_type {rt : Ty} (row : RowTy rt) {y : Owned} (h : HasType (Inventory.of []) rt (okValue y)) :
    ∃ T E, rt = Ty.result T E ∧ isPrimitive T = true ∧ HasType (Inventory.of []) T y := by
  cases row with
  | primitive prim =>
    cases rt with
    | int _ _ => cases h
    | float _ => cases h
    | unit => cases h
    | _ => cases prim
  | bool =>
    have h : HasType (Inventory.of []) (.named (.prelude "Bool") [] [] []) (okValue y) := h
    obtain ⟨ps, variant, eq, held, typed⟩ := variant_parts namedRow_bool
      (Inventory.of_find?_prelude [] prelude_bool) rfl h (k := 0) rfl
    have held : some ({ name := "False" } : Variant) = some variant := held
    cases held
    cases eq
    have typed : PartsTyped (Inventory.of []) [] (.full y .nil) := typed
    cases typed
  | @checked T E prim _ =>
    obtain ⟨u, eq, typed⟩ := ok_of_tag h rfl
    have same : y = u := by
      have parts : Parts.full y .nil = Parts.full u .nil := (Owned.agg.inj eq).2.2
      exact (Parts.full.inj parts).1
    exact ⟨T, E, rfl, prim, same ▸ typed⟩

/-! ## A site's terms in the frame after the act -/

/-- A term has a value and its type in a frame. -/
structure Read (fr : RelFrame (siteRelSetting src)) (t : Term) (u : Owned) (T : Ty) : Prop where
  type : typeOf (siteRelSetting src) fr.tyOf t = some (MT.owned T)
  value : evalVal (siteRelSetting src) fr t = some (Val.ofOwned u)

theorem Read.at_name {fr : RelFrame (siteRelSetting src)} {t : Term} {u : Owned} {T : Ty} (h : Read fr t u T)
    {lay : Layouts} {env : FactEnv} {x : String} (look : List.lookup x env = some (u, T)) :
    OperandAt fr lay env t (.name x) := by
  refine ⟨h.type.trans ?_, h.value.trans ?_⟩
  · change _ = ((factFrame (Inventory.of []) [] lay env).tyOf x).map MT.owned
    rw [FactsExact.factFrame_tyOf, look]
    rfl
  · rw [evalVal_name, look]
    rfl

private theorem argument_fresh {t : Term} (h : Argument t) : "%quotient bound" ∉ Frames.occ t := by
  induction h with
  | literal => simp [Frames.occ]
  | named fresh => simpa [Frames.occ] using fun eq => fresh eq.symm
  | payload fresh => simpa [Frames.occ] using fun eq => fresh eq.symm
  | binary _ _ left right => simp [Frames.occ, Frames.occs, left, right]

/-- The bound variable of a family changes no such term. -/
theorem Read.under {fr : RelFrame (siteRelSetting src)} {t : Term} {u : Owned} {T : Ty} (h : Read fr t u T)
    (form : Argument t) (z : Int) : Read (fr.bind "%quotient bound" z) t u T :=
  ⟨(RelSubst.typeOf_bind fr _ z t (argument_fresh form)).trans h.type,
    (RelSubst.evalVal_bind fr _ z t (argument_fresh form)).trans h.value⟩

/-- The value node a name stands for, read by that name. -/
theorem node_read {st : SiteState src} (wf : st.WellFormed = true) {v : SValuation}
    {n : SNode (siteStateSetting src)} (mem : n ∈ st.nodes) {sv : SVal} (kind : n.kind = .val sv) {u : Owned}
    (content : contentIn (evalAll _ v st) n.name = some (.owned u)) {T : Ty} (type : n.ty = MT.owned T)
    (entry now : Store) (history : (siteStateSetting src).History) :
    Read (frameOf _ st (evalAll _ v st) entry now history) (.name n.name) u T := by
  refine ⟨?_, evalVal_node wf mem kind content entry now history⟩
  have found := frame_node_owned wf mem kind content entry now history
  change (frameOf _ st (evalAll _ v st) entry now history).tyOf n.name = _
  unfold RelFrame.tyOf
  rw [found]
  exact congrArg some type

/-- An operand read before an act is read alike after it. -/
theorem operand_read {st next : SiteState src} (wf : st.WellFormed = true) (wf' : next.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ next.nodes) {v w : SValuation} (kept : KeepsInputs st v w) {x : String}
    (ready : st.isVal (st.canon x) = true) {u : Owned} (held : OperandHolds _ st v x (.owned u)) {T : Ty}
    (type : (st.tyOf (st.canon x)).bind MT.ownedTy? = some T)
    (entry now : Store) (history : (siteStateSetting src).History) :
    Read (frameOf _ next (evalAll _ w next) entry now history) (st.termOf x) u T := by
  obtain ⟨n, mem, called, sv, kind⟩ := isVal_mem ready
  obtain ⟨content, ty, at_, typed⟩ := held
  rw [at_] at type
  have own : ty = MT.owned T := ownedTy_some type
  subst own
  rw [← called] at content at_
  have node : n.ty = MT.owned T := by
    rw [tyOf_of_mem (wf_parts wf).1 mem] at at_
    exact Option.some.inj at_
  have later : contentIn (evalAll _ w next) n.name = some (.owned u) := by
    rw [content_sub w wf wf' sub n mem, ← kept n mem]
    exact content
  have named := node_read wf' (sub n mem) kind later node entry now history
  unfold State.termOf
  rw [← called, node?_of_mem (wf_parts wf).1 mem]
  split
  · next b s z t heq =>
    have here := val_content wf mem kind content
    rw [Option.some.inj heq] at here
    have same : Held.owned (.int b s z) = .owned u := Option.some.inj here
    cases same
    have type : MT.owned T = MT.owned (.int b s) := ChapterInput.int_type (typedHeld_owned typed)
    cases type
    exact ⟨rfl, rfl⟩
  · exact named

/-! ## The payload of a checked result -/

private theorem result_cells (src : Source) {T E : Ty} (prim : isPrimitive T = true) :
    (siteRelSetting src).variants (MT.owned (Ty.result T E)) = some ["Ok", "Err"] ∧
      (siteRelSetting src).payloadField (MT.owned (Ty.result T E)) "Ok" "value" = some (0, MT.owned T) := by
  have found := site_prelude src Values.prelude_result
  have parts : (rowOf (siteInput src).inv (.named (.prelude "Result") [T, E] [] [])).parts = .payloadFieldsOwned :=
    rowOf_enum Values.namedRow_result found rfl
  have tag : (siteInput src).tagged (MT.owned (Ty.result T E)) =
      some [{ name := "Ok", fields := [{ name := "value", ty := Ty.param 0 }] },
        { name := "Err", fields := [{ name := "error", ty := Ty.param 1 }] }] := by
    change (if (rowOf (siteInput src).inv (.named (.prelude "Result") [T, E] [] [])).parts == .payloadFieldsOwned then
      ((siteInput src).inv.find? (.prelude "Result")).map (·.variantsByTag (.prelude "Result")) else none) = _
    rw [parts, found]
    rfl
  have cells : (siteInput src).cells.variants (Ty.result T E) = [[T], [E]] :=
    (payloadTypes_enum parts found).trans rfl
  have mode : partMode T = some (.owned T) := by
    cases T with
    | run _ _ => cases prim
    | _ => rfl
  constructor
  · change (siteInput src).variants (MT.owned (Ty.result T E)) = _
    unfold ChapterInput.variants
    rw [tag]
    rfl
  · change (siteInput src).payloadField (MT.owned (Ty.result T E)) "Ok" "value" = _
    simp only [ChapterInput.payloadField]
    rw [tag]
    change ((siteInput src).cells.variants (Ty.result T E))[0]?.bind
      (fun us => us[0]?.bind fun u => (partMode u).map fun m => (0, m)) = _
    rw [cells]
    exact congrArg (Option.map fun m => (0, m)) mode

/-- The payload of an `Ok` result, read below its name. -/
private theorem payload_read {fr : RelFrame (siteRelSetting src)} (free : fr.bound = []) {x : String} {root : Root}
    {T E : Ty} {y : Owned} (prim : isPrimitive T = true)
    (found : fr.lookup x = some { name := x, root, held := .owned (okValue y), ty := MT.owned (Ty.result T E) }) :
    Read fr (.payload (.name x) "Ok" "value") y T := by
  obtain ⟨variants, field⟩ := result_cells src (E := E) prim
  have none_ : List.lookup x fr.bound = none := by rw [free]; rfl
  have read : readAt (siteRelSetting src) fr false (.name x) =
      some (.held root (.owned (okValue y)), MT.owned (Ty.result T E), false) := by
    simp only [readAt, none_, found]
    rfl
  have type : fr.tyOf x = some (MT.owned (Ty.result T E)) := by
    unfold RelFrame.tyOf
    rw [none_, found]
    rfl
  constructor
  · change (fr.tyOf x).bind (fun ty => ((siteRelSetting src).payloadField ty "Ok" "value").map (·.2)) = _
    rw [type]
    change ((siteRelSetting src).payloadField (MT.owned (Ty.result T E)) "Ok" "value").map (·.2) = _
    rw [field]
    rfl
  · have step : stepPayload (siteRelSetting src) "Ok" "value"
        (.held root (.owned (okValue y)), MT.owned (Ty.result T E), false) = some (.value y, MT.owned T, false) := by
      unfold stepPayload
      dsimp only
      rw [variants, field]
      rfl
    change (((readAt (siteRelSetting src) fr false (.name x)).bind (stepPayload _ "Ok" "value")).bind
      fun (c, _, _) => c.value?).map Val.ofOwned = _
    rw [read]
    change ((stepPayload (siteRelSetting src) "Ok" "value"
      (.held root (.owned (okValue y)), MT.owned (Ty.result T E), false)).bind
      fun (c, _, _) => c.value?).map Val.ofOwned = _
    rw [step]
    rfl

/-- The route `Ok` of a recorded fact selects a result with a payload. -/
private theorem selected_ok {fr : RelFrame (siteRelSetting src)} (free : fr.bound = []) {x : String} {root : Root}
    {rt : Ty} {z : Owned} (row : RowTy rt) (typed : HasType (Inventory.of []) rt z)
    (found : fr.lookup x = some { name := x, root, held := .owned z, ty := MT.owned rt })
    (route : Holds (siteRelSetting src) fr (routeTest x "Ok")) : ∃ y, z = okValue y := by
  have none_ : List.lookup x fr.bound = none := by rw [free]; rfl
  have read : readAt (siteRelSetting src) fr false (.name x) =
      some (.held root (.owned z), MT.owned rt, false) := by
    simp only [readAt, none_, found]
    rfl
  have test : ((readAt (siteRelSetting src) fr false (.name x)).bind
      fun (c, ty, _) => c.value?.map fun w => (ty, w)).bind
        (holdsVariant (siteRelSetting src) false "Ok") = some true := route
  rw [read] at test
  have test : holdsVariant (siteRelSetting src) false "Ok" (MT.owned rt, z) = some true := test
  unfold holdsVariant at test
  dsimp only at test
  cases row with
  | primitive prim =>
    have none_ : (siteRelSetting src).variants (MT.owned rt) = none := by
      cases rt with
      | int _ _ => rfl
      | float _ => rfl
      | unit => rfl
      | _ => cases prim
    rw [none_] at test
    cases test
  | bool =>
    have found := site_prelude src prelude_bool
    have parts : (rowOf (siteInput src).inv (.named (.prelude "Bool") [] [] [])).parts = .payloadFieldsOwned :=
      rowOf_enum namedRow_bool found rfl
    have names : (siteRelSetting src).variants (MT.owned Ty.bool) = some ["False", "True"] := by
      change (if (rowOf (siteInput src).inv (.named (.prelude "Bool") [] [] [])).parts == .payloadFieldsOwned then
        ((siteInput src).inv.find? (.prelude "Bool")).map (·.variantsByTag (.prelude "Bool")) else none).map
          (·.map (·.name)) = _
      rw [parts, found]
      rfl
    rw [names] at test
    have no : indexIn "Ok" ["False", "True"] = none := by simp [indexIn]
    simp [no] at test
  | @checked T E prim _ =>
    rw [(result_cells src (E := E) prim).1] at test
    have first : indexIn "Ok" ["Ok", "Err"] = some 0 := by simp [indexIn]
    simp only [first] at test
    cases tag : z.tag? with
    | none => simp [tag] at test
    | some k =>
      have zero : k = 0 := by simpa [tag] using test
      subst zero
      obtain ⟨y, eq, _⟩ := ok_of_tag typed tag
      exact ⟨y, eq⟩

/-! ## The names of the table -/

/-- The site's terms for r, a and b read as the names of an application. -/
private theorem application_reads {fr : RelFrame (siteRelSetting src)} {lay : Layouts} {env : FactEnv} {v : String}
    {ok : Bool} {terms : List Term} {tys : List Ty} {ws : List Owned} {rt R : Ty} {z y : Owned}
    (result : Read fr (if ok then .payload (.name v) "Ok" "value" else .name v) y R)
    (at_r : List.lookup "r" env = some (y, R))
    (others : ∀ x, x ≠ "r" → List.lookup x env = List.lookup x (appEnv tys ws rt z))
    (count : tys.length = terms.length) (values : tys.length = ws.length)
    (each : ∀ (i : Nat) t u T, terms[i]? = some t → ws[i]? = some u → tys[i]? = some T → Read fr t u T) :
    Reads fr lay env (names tys.length) (binding v terms ok) := by
  have first : OperandAt fr lay env ((Term.name "r").substMany (binding v terms ok)) (.name "r") := by
    have eq : (Term.name "r").substMany (binding v terms ok) =
        if ok then Term.payload (.name v) "Ok" "value" else .name v := by
      simp [Term.substMany, binding]
    rw [eq]
    exact result.at_name at_r
  intro x mem
  cases tys with
  | nil =>
    obtain rfl := List.mem_singleton.mp mem
    exact first
  | cons T tys =>
    cases terms with
    | nil => cases count
    | cons t terms =>
      cases ws with
      | nil => cases values
      | cons u ws =>
        have second : OperandAt fr lay env ((Term.name "a").substMany (binding v (t :: terms) ok)) (.name "a") := by
          have eq : (Term.name "a").substMany (binding v (t :: terms) ok) = t := by
            simp [Term.substMany, List.lookup, binding, opdName]
          rw [eq]
          refine (each 0 t u T rfl rfl rfl).at_name ((others "a" (by decide)).trans ?_)
          simp [appEnv, List.lookup, opdName, List.range_succ_eq_map]
        cases tys with
        | nil =>
          have mem : x ∈ ["r", "a"] := mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl
          · exact first
          · exact second
        | cons U tys =>
          cases terms with
          | nil => cases count
          | cons t' terms =>
            cases ws with
            | nil => cases values
            | cons u' ws =>
              have mem : x ∈ ["r", "a", "b"] := by simpa [OperationFacts.names] using mem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
              rcases mem with rfl | rfl | rfl
              · exact first
              · exact second
              · have eq : (Term.name "b").substMany (binding v (t :: t' :: terms) ok) = t' := by
                  simp [Term.substMany, List.lookup, binding, opdName]
                rw [eq]
                refine (each 1 t' u' U rfl rfl rfl).at_name ((others "b" (by decide)).trans ?_)
                simp [appEnv, List.lookup, opdName, List.range_succ_eq_map]

private theorem ok_result {tys : List Ty} {ws : List Owned} {T E : Ty} {z y : Owned} :
    List.lookup "r" (okEnv (appEnv tys ws (Ty.result T E) z) y) = some (y, T) := by
  unfold okEnv
  rw [FactsExact.lookup_r]
  simp [List.lookup, Ty.result, Ty.prelude]

private theorem ok_others {env : FactEnv} {y : Owned} {x : String} (h : x ≠ "r") :
    List.lookup x (okEnv env y) = List.lookup x env := by
  unfold okEnv
  dsimp only
  rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h]
  exact lookup_filter_ne "r" x h env

/-! ## The domain of a checked unary row -/

private theorem unary_targs {q : String} (known : q = "ineg.defined" ∨ q = "iabs.defined") (ts tys : List Ty)
    (vs : List Val) : opRowValue q ts tys vs = opRowValue q [] tys vs := by
  have same {o : Op} (rows : o.rows = [rowDefined1]) : Op.apply o ts = Op.apply o [] := by
    funext os
    rw [Op.apply_single rows, Op.apply_single rows]
    rfl
  rcases known with rfl | rfl
  · unfold opRowValue
    rw [FactsExact.spell_inegDefined]
    dsimp only
    rw [same (by rfl)]
  · unfold opRowValue
    rw [FactsExact.spell_iabsDefined]
    dsimp only
    rw [same (by rfl)]

/-- A site names the operand type in the query that the table leaves to the
operand. The two queries have one value. -/
private theorem unary_query {fr : RelFrame (siteRelSetting src)} {lay : Layouts} {env : FactEnv} {t : Term}
    {x : Owned} {T : Ty} {q : String} (known : q = "ineg.defined" ∨ q = "iabs.defined") (numeric : Numeric T)
    (read : Read fr t x T) (look : List.lookup "a" env = some (x, T))
    (table : relHolds (Inventory.of []) [] lay env (.bare (.row q [] (.cons (tOpd 0) .nil)))) :
    evalRel (siteRelSetting src) fr (.bare (.row q [tyName T] (.cons t .nil))) = some true := by
  have query : opRowQuery q = true := by
    unfold opRowQuery
    rcases known with rfl | rfl
    · rw [FactsExact.spell_inegDefined]
      rfl
    · rw [FactsExact.spell_iabsDefined]
      rfl
  have named : (siteRelSetting src).named (tyName T) = some (MT.owned T) := by
    obtain ⟨n, hn⟩ := numeric
    have eq := Values.NumTy.ofTy?_ty hn
    subst eq
    change (numTyNamed? (tyName n.ty)).map MT.owned = _
    rw [DomainAtom.numTy_named n (by cases n with
      | int i => cases i <;> decide
      | float f => cases f <;> decide)]
    rfl
  let fact := factFrame (Inventory.of []) [] lay env
  have left : typeOf (factSetting (Inventory.of []) [] lay) fact.tyOf (tOpd 0) = some T := by
    change fact.tyOf "a" = _
    rw [FactsExact.factFrame_tyOf, look]
    rfl
  have right : evalVal (factSetting (Inventory.of []) [] lay) fact (tOpd 0) = some (Val.ofOwned x) := by
    change evalVal _ fact (.name "a") = _
    rw [evalVal_name, look]
    rfl
  have table : evalQuery (factSetting (Inventory.of []) [] lay) fact q [] (.cons (tOpd 0) .nil) = some true :=
    (FactsExact.evalRel_bare_row_nil (σ := factSetting (Inventory.of []) [] lay) (f := fact) query).symm.trans table
  have table : (match opRowValue q [] [T] [Val.ofOwned x] with
      | some (.other w) => w.bool?
      | _ => none) = some true := by
    unfold evalQuery at table
    simp only [typesOf, evalVals, left, right] at table
    exact table
  have site : evalRel (siteRelSetting src) fr (.bare (.row q [tyName T] (.cons t .nil))) =
      evalQuery (siteRelSetting src) fr q [MT.owned T] (.cons t .nil) := by
    have names : [tyName T].mapM (siteRelSetting src).named = some [MT.owned T] := by
      simp only [List.mapM_cons, List.mapM_nil, named]
      rfl
    simp only [evalRel, names]
    exact ite_eq_left (c := (siteRelSetting src).rowQuery q = true) query
  rw [site]
  unfold evalQuery
  simp only [typesOf, evalVals, read.type, read.value]
  change (match opRowValue q [T] [T] [Val.ofOwned x] with
      | some (.other w) => w.bool?
      | _ => none) = some true
  rw [unary_targs known]
  exact table

/-- The one clause of that domain at an occurrence. -/
private theorem unary_clause {E : Occurrence} {v : String} {t : Term} {T : Ty} {q : String}
    (known : E.op = .inegChecked ∧ q = "ineg.defined" ∨ E.op = .iabsChecked ∧ q = "iabs.defined")
    (tys : E.tys = [T]) (targs : E.targs = [] ∨ E.targs = [T]) :
    resultClauses E v [t] [] false (.onOk (.plain (.bare (.row q [] (.cons (tOpd 0) .nil))))) =
      [(.rel (.bare (.row q [tyName T] (.cons t .nil))), some (v, "Ok"))] := by
  cases E
  dsimp only at known tys targs
  subst tys
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases targs with rfl | rfl <;> rfl

private theorem unary_operand {op : Op} (known : op = .inegChecked ∨ op = .iabsChecked) {targs tys : List Ty}
    {row : ScalarRow} {rt : Ty} (selected : op.select? (Inventory.of []) [] targs tys = some (row, rt)) :
    ∃ T, tys = [T] ∧ (targs = [] ∨ targs = [T]) := by
  obtain ⟨mem, has, admitted⟩ := Op.select?_some selected
  have inside : row ∈ op.rows := by
    unfold Op.rows
    exact List.mem_filter.mpr ⟨mem, has⟩
  have is : row = rowChecked1 := by
    rcases known with rfl | rfl <;> exact List.mem_singleton.mp inside
  subst is
  change admitsSigned1 (fun t => Ty.result t Ty.overflow) (Inventory.of []) [] op targs tys = some rt at admitted
  unfold admitsSigned1 at admitted
  split at admitted
  · split at admitted
    · rename_i t given
      simp only [Bool.and_eq_true] at given
      refine ⟨t, rfl, ?_⟩
      rcases targs with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · exact .inl rfl
      · have eq : a = t := (Ty.beq_iff _ _).mp given.1
        exact .inr (by rw [eq])
      · cases given.1
    · cases admitted
  · cases admitted

/-! ## Truth of the clauses -/

/-- What an operation read and gave: the values its operands held before the
act and the value its name holds after it. -/
structure Performed (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) (occ : Occurrence) (row : ScalarRow) (rt : Ty) (v w : SValuation)
    (ws : List Owned) (z : Owned) : Prop where
  result : ty = MT.owned rt
  count : args.length = ws.length
  operands : ∀ x u, (x, u) ∈ args.zip ws → OperandHolds _ st v x (.owned u)
  value : row.eval occ.op occ.targs ws = some z
  holds : contentIn (evalAll _ w (st.perform (.row name r args ty)))
    ((st.perform (.row name r args ty)).canon name) = some (.owned z)

/-- The operands of a loud row are values of its operand types. -/
theorem operands_typed {st : SiteState src} {r : String} {args : List String} {occ : Occurrence}
    {ws : List Owned} {v : SValuation}
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (numeric : ∀ t ∈ occ.tys, Numeric t) (count : args.length = ws.length)
    (held : ∀ x u, (x, u) ∈ args.zip ws → OperandHolds _ st v x (.owned u)) :
    OperandsTyped (Inventory.of []) occ.tys ws := by
  have types := (readOccurrence_spec read).2.2.1
  refine ⟨(DomainAtom.mapM_length types).trans count, fun p mem => ?_⟩
  obtain ⟨T, u⟩ := p
  obtain ⟨i, ht, hu⟩ := zip_get mem
  obtain ⟨x, hx, found⟩ := mapM_get types ht
  obtain ⟨_, ty, at_, typed⟩ := held x u (zip_mem hx hu)
  rw [at_] at found
  have own : ty = MT.owned T := ownedTy_some found
  subst own
  exact numeric_typed (numeric T (List.mem_of_getElem? ht)) (typedHeld_owned typed)

theorem results_true (laws : StateLaws (siteStateSetting src)) {st : SiteState src} {name r : String}
    {args : List String} {ty : (siteStateSetting src).Ty} {occ : Occurrence} {row : ScalarRow} {rt : Ty}
    {a b : ArrivalAt (siteStateSetting src)} {v w : SValuation} {ws : List Owned} {z : Owned}
    (wf : st.WellFormed = true) (formed : (Act.row name r args ty).formedIn st = true)
    (free : st.has "%quotient bound" = false) (apart : name ≠ "%quotient bound")
    (cover : CoversUnder _ st a v) (folds : StoresFold a) (kept : KeepsInputs st v w)
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt))
    (loud : silent occ.op rt = false) (run : Performed st name r args ty occ row rt v w ws z)
    {s : Stated} {route : Option (String × String)}
    (mem : (s, route) ∈ rowClauses st args occ row ((st.perform (.row name r args ty)).canon name))
    (chosen : ∀ x k, route = some (x, k) → Holds (siteRelSetting src)
      (frameOf _ (st.perform (.row name r args ty)) (evalAll _ w (st.perform (.row name r args ty)))
        b.entry b.store b.history) (routeTest x k)) :
    Holds (siteRelSetting src) (frameOf _ (st.perform (.row name r args ty))
      (evalAll _ w (st.perform (.row name r args ty))) b.entry b.store b.history) s := by
  obtain ⟨rfl, count, held, value, content⟩ := run
  obtain ⟨sub, wf'⟩ := Identities.perform_ok laws wf formed
  have parts : (st.fresh name && args.all st.readsVal && st.operandTypes r (args.map st.canon)) = true := formed
  simp only [Bool.and_eq_true] at parts
  obtain ⟨⟨fresh, reads⟩, _⟩ := parts
  obtain ⟨n, ys, found⟩ := DescribeProof.applyRow_found laws wf fresh r args (MT.owned rt)
  have term (x : String) (hx : x ∈ args) : Argument (st.termOf x) := by
    have ready : st.isVal (st.canon x) = true := List.all_eq_true.mp reads x hx
    obtain ⟨m, node, eq, _⟩ := isVal_mem ready
    exact term_argument st x fun h => not_named free node (eq.trans h)
  have away : (st.perform (.row name r args (MT.owned rt))).canon name ≠ "%quotient bound" :=
    result_name st name r args (MT.owned rt) wf free apart fresh
  have foundMem : n ∈ (st.perform (.row name r args (MT.owned rt))).nodes := found.mem
  have called : n.name = (st.perform (.row name r args (MT.owned rt))).canon name := found.called
  generalize st.perform (.row name r args (MT.owned rt)) = next at *
  let fr : RelFrame (siteRelSetting src) := frameOf _ next (evalAll _ w next) b.entry b.store b.history
  have bound : fr.bound = [] := rfl
  rw [← called] at content away
  have entry : fr.lookup n.name =
      some { name := n.name, root := .binding ([], 0) n.name, held := .owned z, ty := MT.owned rt } := by
    have h := frame_node_owned wf' foundMem found.kind content b.entry b.store b.history
    rw [found.type] at h
    exact h
  have whole : Read fr (.name n.name) z rt :=
    node_read wf' foundMem found.kind content found.type b.entry b.store b.history
  obtain ⟨_, _, types, _, context, targs, _⟩ := readOccurrence_spec read
  have loud_ : occ.op.isChecked = true ∨ rt ≠ Ty.bool := by
    cases checked : occ.op.isChecked with
    | true => exact .inl rfl
    | false =>
      refine .inr fun eq => ?_
      rw [eq] at loud
      have quiet : (!occ.op.isChecked && true) = false := loud
      rw [checked] at quiet
      cases quiet
  obtain ⟨numeric, rowTy⟩ := loud_types selected loud_
  have typed := operands_typed read numeric count held
  have resultTyped := resultsInResultType [] _ _ _ _ _ _ _ selected typed value
  have terms (i : Nat) (t : Term) (u : Owned) (T : Ty) (ht : (args.map st.termOf)[i]? = some t)
      (hu : ws[i]? = some u) (hT : occ.tys[i]? = some T) : Read fr t u T ∧ Argument t := by
    rw [List.getElem?_map] at ht
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨y, hy, type⟩ := mapM_get types hT
    rw [hx] at hy
    cases hy
    have inside := List.mem_of_getElem? hx
    exact ⟨operand_read wf wf' sub kept (List.all_eq_true.mp reads x inside) (held x u (zip_mem hx hu)) type
      b.entry b.store b.history, term x inside⟩
  have ints : ∀ (t : (siteStateSetting src).Ty) (bits : Nat) (signed : Bool) (u : Owned),
      MT.ownedTy? t = some (.int bits signed) → (siteStateSetting src).typed u t = true →
        ∃ k, u = .int bits signed k := by
    intro t bits signed u ht hu
    cases ownedTy_some ht
    exact ChapterInput.typed_integer (I := siteInput src) hu
  have literals : SingletonIntervals occ ws := by
    refine (occurrence_reads ints wf read count held (f := fr) (operands := args.map st.termOf)
      (List.length_map _) fun t u mem => ?_).itvs
    obtain ⟨i, ht, hu⟩ := zip_get mem
    obtain ⟨T, hT⟩ := get_of_length typed.1.symm hu
    exact (terms i t u T ht hu hT).1.value
  have intervals : IntervalsRead (allIntervals st args occ) ws :=
    memberIntervals laws ints wf cover folds count held types (fun t k mem => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨T, hT⟩ := get_of_length typed.1.symm hi
      exact int_mem (typed.2 (T, t.val k) (zip_mem hT hi))) literals
  have admits : (allIntervals st args occ).ctx.Admits ws := by
    intro i bits signed k hi
    unfold FactCtx.itv
    split
    · rename_i J known
      obtain ⟨_, _, k', hk, inside⟩ := intervals i J known
      rw [hi] at hk
      cases hk
      exact inside
    · obtain ⟨T, hT⟩ := get_of_length typed.1.symm hi
      exact widest (numeric T (List.mem_of_getElem? hT)) (typed.2 (T, .int bits signed k) (zip_mem hT hi))
  have tys_ : (allIntervals st args occ).ctx.tys = occ.tys := context
  have targs_ : (allIntervals st args occ).ctx.targs = occ.targs := targs
  have application : Application (allIntervals st args occ).op row (allIntervals st args occ).ctx ws rt z := by
    constructor
    · rw [tys_, targs_]
      exact selected
    · exact admits
    · rw [tys_]
      exact typed
    · rw [targs_]
      exact value
  obtain ⟨fact, given, clause⟩ := List.mem_flatMap.mp mem
  have table := application.holds Layouts.machine given
  have shape := step_shape application.selected fact given
  rw [tys_] at table shape
  have sizes : occ.tys.length = (args.map st.termOf).length := by
    rw [List.length_map]
    exact DomainAtom.mapM_length types
  have here (f : RelFrame (siteRelSetting src)) (into : ∀ t u T, Read fr t u T → Argument t → Read f t u T) :
      Reads f Layouts.machine (appEnv occ.tys ws rt z) (names occ.tys.length)
        (binding n.name (args.map st.termOf) false) :=
    application_reads (rt := rt) (z := z) (into _ _ _ whole (.named away)) (FactsExact.lookup_r ..)
      (fun _ _ => rfl) sizes typed.1 fun i t u T ht hu hT => (terms i t u T ht hu hT).elim (into t u T)
  rw [← called] at clause
  rcases shape with shape | unary
  · cases shape with
    | body body =>
      exact (body_holds body (here fr fun _ _ _ h _ => h) (fun j => here _ fun _ _ _ h form => h.under form j)
        table clause).2
    | @payload g body =>
      have way : route = some (n.name, "Ok") := by
        have stable : ∀ t ∈ args.map st.termOf, Over (fun _ => True) t := by
          intro t mem
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
          exact ⟨(Extend.termOf_form st x).1, fun _ _ => trivial⟩
        rw [sizes] at body
        exact (body_formed (ok := true) body stable (binding_over trivial stable true) clause).1
      obtain ⟨y, rfl⟩ := selected_ok bound rowTy resultTyped entry (chosen _ _ way)
      obtain ⟨T, E, rfl, prim, _⟩ := ok_type rowTy resultTyped
      have inner : Read fr (.payload (.name n.name) "Ok" "value") y T := payload_read bound prim entry
      have paid (f : RelFrame (siteRelSetting src)) (into : ∀ t u T, Read fr t u T → Argument t → Read f t u T) :
          Reads f Layouts.machine (okEnv (appEnv occ.tys ws (Ty.result T E) (okValue y)) y)
            (names occ.tys.length) (binding n.name (args.map st.termOf) true) :=
        application_reads (rt := Ty.result T E) (z := okValue y) (into _ _ _ inner (.payload away)) ok_result
          (fun _ h => ok_others h) sizes typed.1 fun i t u T ht hu hT => (terms i t u T ht hu hT).elim (into t u T)
      have holds := table y (by rw [FactsExact.lookup_r]; rfl)
      exact (body_holds body (paid fr fun _ _ _ h _ => h) (fun j => paid _ fun _ _ _ h form => h.under form j)
        holds clause).2
  · obtain ⟨known, rfl⟩ := unary
    have known : occ.op = .inegChecked ∨ occ.op = .iabsChecked := known
    obtain ⟨T, one_, own⟩ := unary_operand known selected
    have size : (args.map st.termOf).length = 1 := by rw [← sizes, one_]; rfl
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp size
    have valueSize : ws.length = 1 := by rw [← typed.1, one_]; rfl
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp valueSize
    have operand : Read fr t u T := (terms 0 t u T (by rw [ht]; rfl) (by rw [hu]; rfl) (by rw [one_]; rfl)).1
    have number : Numeric T := numeric T (by rw [one_]; exact List.mem_cons_self)
    rw [ht] at clause
    have finish {q : String} (query : q = "ineg.defined" ∨ q = "iabs.defined")
        (which : (allIntervals st args occ).op = .inegChecked ∧ q = "ineg.defined" ∨
          (allIntervals st args occ).op = .iabsChecked ∧ q = "iabs.defined")
        (atom : exactAtom (allIntervals st args occ).op.exactOf = .bare (.row q [] (.cons (tOpd 0) .nil))) :
        Holds (siteRelSetting src) fr s := by
      rw [atom] at clause table
      rw [unary_clause which one_ own] at clause
      cases List.mem_singleton.mp clause
      obtain ⟨y, rfl⟩ := selected_ok bound rowTy resultTyped entry (chosen _ _ rfl)
      have holds := table y (by rw [FactsExact.lookup_r]; rfl)
      refine unary_query query number operand ((ok_others (by decide)).trans ?_) holds
      rw [one_, hu]
      simp [appEnv, List.lookup, opdName, List.range_succ_eq_map]
    rcases known with eq | eq
    · have eq : (allIntervals st args occ).op = .inegChecked := eq
      exact finish (.inl rfl) (.inl ⟨eq, rfl⟩) (by rw [eq]; rfl)
    · have eq : (allIntervals st args occ).op = .iabsChecked := eq
      exact finish (.inr rfl) (.inr ⟨eq, rfl⟩) (by rw [eq]; rfl)

#print axioms results_true

end Kernel.SiteSteps
