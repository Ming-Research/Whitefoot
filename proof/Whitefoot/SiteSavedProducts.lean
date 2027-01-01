module

public import Whitefoot.SiteProductProof
public import Whitefoot.SiteRowTypes
public import Whitefoot.DescribeProof.VersionsKept

/-!
# The products a path saves hold at its values [PRF-1, STATE-3]

The walk of a site saves the result of each exact multiplication a path has
made, for the certificates that scale a step. A saved product is a node of the
state with that row and those operands (`SavedNode`) that holds a value
(`SavedHere`). Such a node holds the product of its operands
(`SavedHere.valid`). Both last while the state grows and its values stay
(`SavedHere.kept`). A multiplication whose domain is derived makes one
(`row_saved`), so every product an edge saves is one at each valuation the edge's
steps leave (`performs_saved`). At a join the walk keeps the first input's name
of a product each input has: it holds a value where the name of the input taken
does (`SavedHere.of_same`).
-/

@[expose] public section


namespace Kernel.SiteProductProof

open StateProof StateProof.Growing SiteSteps QuotientProof

variable {src : Source} {st st' : SiteState src} {v w : SValuation} {p q : String × String × String}

/-- The two operands and the result of an exact multiplication the state has a
node of, the three of one type. -/
def SavedNode (st : SiteState src) (p : String × String × String) : Prop :=
  ∃ r ys Ts ty, (rowKeyParts r).1 = "*" ∧ (rowKeyParts r).2.mapM numTyNamed? = some Ts ∧
    (⟨p.2.2, .val (.row r ys), ty⟩ : SNode (siteStateSetting src)) ∈ st.nodes ∧
    (ys = [p.1, p.2.1] ∨ ys = [p.2.1, p.1]) ∧ st.tyOf p.1 = some ty ∧ st.tyOf p.2.1 = some ty

/-- Such a node that holds a value. -/
def SavedHere (st : SiteState src) (v : SValuation) (p : String × String × String) : Prop :=
  SavedNode st p ∧ ∃ u, contentIn (evalAll _ v st) p.2.2 = some (.owned u)

/-! ## A state that grows -/

private theorem type_grows (wf' : st'.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ st'.nodes) {x : String}
    {t : (siteStateSetting src).Ty} (type : st.tyOf x = some t) : st'.tyOf x = some t := by
  obtain ⟨n, found, rfl⟩ := Option.map_eq_some_iff.1 (show (st.node? x).map (·.ty) = some t from type)
  have found : st.nodes.find? (·.name == x) = some n := found
  obtain rfl : n.name = x := by simpa using List.find?_some found
  exact tyOf_of_mem (wf_parts wf').1 (sub n (List.mem_of_find?_eq_some found))

theorem SavedNode.kept (wf' : st'.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (h : SavedNode st p) : SavedNode st' p := by
  obtain ⟨r, ys, Ts, ty, key, parsed, mem, order, left, right⟩ := h
  exact ⟨r, ys, Ts, ty, key, parsed, sub _ mem, order, type_grows wf' sub left, type_grows wf' sub right⟩

theorem SavedHere.kept (wf : st.WellFormed = true) (wf' : st'.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ st'.nodes) (keeps : KeepsInputs st v w) (h : SavedHere st v p) :
    SavedHere st' w p := by
  obtain ⟨node, u, held⟩ := h
  refine ⟨node.kept wf' sub, u, ?_⟩
  obtain ⟨_, _, _, _, _, _, mem, _, _, _⟩ := node
  exact ((content_sub w wf wf' sub _ mem).trans (keeps _ mem).symm).trans held

/-! ## What it says -/

/-- The product of the operands' values is the value of the result. -/
theorem SavedHere.valid (wf : st.WellFormed = true) (h : SavedHere st v p) :
    ValidProducts (contentIndex (evalAll _ v st)) [p] := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨⟨r, ys, Ts, ty, key, _, mem, order, _, _⟩, u, held⟩ := h
  have present : ∃ w, contentValue (evalAll _ v st) z = some w := ⟨u, contentValue_of held⟩
  rcases order with rfl | rfl
  · exact defined_product wf v key mem present
  · have back := defined_product wf v key mem present
    intro a b c one i j left right
    cases List.mem_singleton.mp one
    rw [Int.mul_comm]
    exact back _ _ _ (List.mem_singleton.mpr rfl) j i right left

/-- So it is of all products saved. -/
theorem valid_of_saved (wf : st.WellFormed = true) {made : HeldProducts} (h : ∀ p ∈ made, SavedHere st v p) :
    ValidProducts (contentIndex (evalAll _ v st)) made := by
  intro x y z mem
  exact (h _ mem).valid wf x y z (List.mem_singleton.mpr rfl)

/-! ## Two results at the same operands -/

/-- The type arguments of a multiplication do not decide its result. -/
private theorem mul_args {ts ts' : List String} {Ts : List Ty} (parsed : ts.mapM numTyNamed? = some Ts)
    {a b u : Owned} (run : (tableOperation "*" ts' [a, b]).toOption = some u) :
    (tableOperation "*" ts [a, b]).toOption = some u := by
  unfold tableOperation at run ⊢
  rw [FactsExact.spell_mul] at run ⊢
  dsimp only at run ⊢
  rw [parsed]
  dsimp only
  cases types : ts'.mapM numTyNamed? with
  | none =>
    rw [types] at run
    cases run
  | some Ts' =>
    rw [types] at run
    dsimp only at run
    have same : Op.apply .mul Ts [a, b] = Op.apply .mul Ts' [a, b] := by
      rw [Op.apply_single rows_mul, Op.apply_single rows_mul]
      rfl
    cases applied : Op.apply .mul Ts' [a, b] with
    | none =>
      rw [applied] at run
      cases domain : Op.domainAt .mul Ts' [a, b] with
      | none =>
        rw [domain] at run
        cases run
      | some ok =>
        rw [domain] at run
        cases ok <;> cases run
    | some value =>
      rw [applied] at run
      rw [same, applied]
      have out : some value = some u := run
      exact out

private theorem filter_holds {α : Type} {f : α → Bool} {o : Option α} {a : α} (h : o.filter f = some a) :
    f a = true := by
  have same := filter_some_eq h
  rw [same] at h
  cases yes : f a with
  | true => rfl
  | false =>
    rw [show (some a).filter f = none by simp [Option.filter, yes]] at h
    cases h

private theorem same_result {r s a b : String} {ys : List String} {Ts : List Ty} {operand : String → Option Owned}
    {u : Owned} (key : (rowKeyParts r).1 = "*") (parsed : (rowKeyParts r).2.mapM numTyNamed? = some Ts)
    (key' : (rowKeyParts s).1 = "*") (order : ys = [a, b] ∨ ys = [b, a])
    (made : ([a, b].mapM operand).bind ((siteStateSetting src).apply s) = some u) :
    (ys.mapM operand).bind ((siteStateSetting src).apply r) = some u := by
  have parts : rowKeyParts r = ("*", (rowKeyParts r).2) := Prod.ext key rfl
  have parts' : rowKeyParts s = ("*", (rowKeyParts s).2) := Prod.ext key' rfl
  rw [pair_eval (src := src) parts'] at made
  obtain ⟨i, left, rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨j, right, run⟩ := Option.bind_eq_some_iff.mp rest
  have here := mul_args parsed run
  rcases order with rfl | rfl
  · rw [pair_eval (src := src) parts, left, right]
    exact here
  · rw [pair_eval (src := src) parts, left, right]
    exact (FactsExact.tableOperation_mul_comm _ _ _).trans here

/-- Of two results of one pair of operands, in either order, one holds a value
where the other does. -/
theorem SavedHere.of_same (wf : st.WellFormed = true) (node : SavedNode st p) (other : SavedHere st v q)
    (same : (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.2.1 ∧ p.2.1 = q.1)) : SavedHere st v p := by
  refine ⟨node, ?_⟩
  obtain ⟨r, ys, Ts, ty, key, parsed, mem, order, left, _⟩ := node
  obtain ⟨⟨s, zs, _, ty', key', _, mem', order', left', right'⟩, u, held⟩ := other
  have types : ty' = ty := by
    rcases same with ⟨one, _⟩ | ⟨one, _⟩
    · rw [one, left'] at left
      exact Option.some.inj left
    · rw [one, right'] at left
      exact Option.some.inj left
  subst types
  have result := val_content wf mem' rfl held
  let operand := operandValue (siteStateSetting src) (evalAll _ v st) st.tyOf
  change ((zs.mapM operand).bind ((siteStateSetting src).apply s)).map Held.owned = some (.owned u) at result
  obtain ⟨out, made, eq⟩ := Option.map_eq_some_iff.mp result
  cases eq
  have range : inTypeRange _ (.owned u) ty' = true := by
    have whole := (node_content wf v mem').symm.trans held
    rw [evalNode_val rfl] at whole
    exact filter_holds (f := fun h => inTypeRange _ h ty') whole
  have turned : ∃ a b, zs = [a, b] ∧ (ys = [a, b] ∨ ys = [b, a]) := by
    rcases same with ⟨one, two⟩ | ⟨one, two⟩ <;> rw [one, two] at order <;> rcases order' with rfl | rfl
    · exact ⟨_, _, rfl, order⟩
    · exact ⟨_, _, rfl, order.symm⟩
    · exact ⟨_, _, rfl, order.symm⟩
    · exact ⟨_, _, rfl, order⟩
  obtain ⟨a, b, rfl, order⟩ := turned
  have here := same_result (src := src) key parsed key' order made
  refine ⟨u, (node_content wf v mem).trans ?_⟩
  rw [evalNode_val rfl]
  change Option.filter _ (((ys.mapM operand).bind ((siteStateSetting src).apply r)).map Held.owned) = _
  rw [here]
  exact filter_some_of range

/-! ## The operation that makes one -/

private theorem sameOperands_mul {r x y : String} {ys : List String}
    (h : (siteStateSetting src).sameOperands (· == ·) r ys [x, y] = true) : ys = [x, y] ∨ ys = [y, x] := by
  unfold StateSetting.sameOperands at h
  rcases Bool.or_eq_true_iff.mp h with same | turned
  · obtain ⟨len, each⟩ := Bool.and_eq_true_iff.mp same
    rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp at len
    · simp at len
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, beq_iff_eq] at each
      obtain ⟨rfl, rfl⟩ := each
      exact .inl rfl
    · simp at len
  · obtain ⟨_, each⟩ := Bool.and_eq_true_iff.mp turned
    rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · cases each
    · cases each
    · simp only [Bool.and_eq_true, beq_iff_eq] at each
      obtain ⟨rfl, rfl⟩ := each
      exact .inr rfl
    · cases each

/-- A row with no fault reads as an operation the table selects. -/
private theorem read_of_clean {r : String} {args : List String} (key : (rowKeyParts r).1 = "*")
    (clean : (siteRowFaults (siteStateParams src) rowDerives st r args).isEmpty = true) :
    ∃ occ row rt, readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ ∧
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt) := by
  have reading : ∀ x, (siteStateParams src).rowReading st r args = some x →
      ∃ occ, readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ ∧
        x = .occurrence (Inventory.of []) [] (withIntervals st args occ) := by
    intro x eq
    change siteRowReading src st r args = some x at eq
    unfold siteRowReading at eq
    rw [key, show ("*" == "array_filled") = false by simp, ite_eq_right Bool.false_ne_true] at eq
    obtain ⟨occ, read, same⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨occ, read, same.symm⟩
  unfold siteRowFaults at clean
  split at clean
  · rename_i inv bounds occ eq
    obtain ⟨occ', read, same⟩ := reading _ eq
    cases same
    split at clean
    · cases clean
    · rename_i some_
      have plain : (withIntervals st args occ').op = occ'.op ∧ (withIntervals st args occ').targs = occ'.targs ∧
          (withIntervals st args occ').tys = occ'.tys := by
        unfold withIntervals
        split <;> exact ⟨rfl, rfl, rfl⟩
      rw [plain.1, plain.2.1, plain.2.2] at some_
      cases selected : occ'.op.select? (Inventory.of []) [] occ'.targs occ'.tys with
      | none =>
        rw [selected] at some_
        exact absurd rfl some_
      | some pair => exact ⟨occ', pair.1, pair.2, read, selected⟩
  · rename_i eq
    obtain ⟨_, _, same⟩ := reading _ eq
    cases same
  · cases clean

private theorem mul_selected {targs tys : List Ty} {row : ScalarRow} {rt : Ty}
    (h : Op.select? (Inventory.of []) [] .mul targs tys = some (row, rt)) :
    tys = [rt, rt] ∧ ∃ b s, rt = .int b s := by
  unfold Op.select? at h
  rw [rows_mul] at h
  obtain ⟨row', mem, found⟩ := List.exists_of_findSome?_eq_some h
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨rt', admitted, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  change admitsInt2 id (Inventory.of []) [] .mul targs tys = some rt at admitted
  unfold admitsInt2 at admitted
  split at admitted
  · rename_i t u
    split at admitted
    · rename_i given
      have is : t = rt := Option.some.inj admitted
      subst is
      simp only [Bool.and_eq_true] at given
      have second : t = u := (Ty.beq_iff _ _).mp given.2
      subst second
      refine ⟨rfl, ?_⟩
      have integer := given.1.2
      cases t with
      | int b s => exact ⟨b, s, rfl⟩
      | param k =>
        have none_ : (boundOf [] k == Bound.int) = true := integer
        simp [boundOf] at none_
      | _ => cases integer
    · cases admitted
  · cases admitted

private theorem taken_clean {act : Act (siteStateSetting src)} {name r : String} {args : List String}
    {ty : (siteStateSetting src).Ty} (is : act = .row name r args ty)
    (clean : (siteRowFaults (siteStateParams src) rowDerives st r args).isEmpty = true) : taken st act = act := by
  subst is
  have decided : ∀ occ, undecided st r args occ = false := by
    intro occ
    unfold undecided
    rw [clean]
    simp
  unfold taken
  dsimp only
  split
  · split
    · rw [decided]
      simp
    · rfl
  · rfl

/-- What a multiplication with no fault leaves, of its source's type. -/
theorem row_node (laws : StateLaws (siteStateSetting src)) (wf : st.WellFormed = true) {name r a b : String}
    {ty : (siteStateSetting src).Ty} (key : (rowKeyParts r).1 = "*")
    (clean : (siteRowFaults (siteStateParams src) rowDerives st r [a, b]).isEmpty = true)
    (formed : (Act.row name r [a, b] ty).formedIn st = true)
    (typed : ∀ occ row rt, readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r [a, b] = some occ →
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt) → silent occ.op rt = false →
      ty = MT.owned rt) :
    SavedNode (st.perform (.row name r [a, b] ty))
      (st.canon a, st.canon b, (st.perform (.row name r [a, b] ty)).canon name) := by
  obtain ⟨occ, row, rt, read, selected⟩ := read_of_clean key clean
  obtain ⟨spelled, parsed, types, _⟩ := readOccurrence_spec read
  have op : Op.mul = occ.op := by
    rw [key, FactsExact.spell_mul] at spelled
    injection spelled with inner
    injection inner
  have chosen := selected
  rw [← op] at chosen
  obtain ⟨both, bits, signed, integer⟩ := mul_selected chosen
  have loud : silent occ.op rt = false := by
    rw [← op, integer]
    rfl
  have result := typed occ row rt read selected loud
  have fresh : st.fresh name = true := by
    have parts : (st.fresh name && [a, b].all st.readsVal && st.operandTypes r ([a, b].map st.canon)) = true := formed
    simp only [Bool.and_eq_true] at parts
    exact parts.1.1
  obtain ⟨sub, wf'⟩ := Identities.perform_ok laws wf formed
  obtain ⟨m, ys, found⟩ := DescribeProof.applyRow_found laws wf fresh r [a, b] ty
  have is : m = ⟨(st.perform (.row name r [a, b] ty)).canon name, .val (.row r ys), ty⟩ := by
    have one := found.called
    have two := found.kind
    have three := found.type
    cases m
    dsimp only at one two three
    rw [one, two, three]
    rfl
  simp only [List.mapM_cons, List.mapM_nil] at types
  rw [both] at types
  obtain ⟨one, left, rest⟩ := Option.bind_eq_some_iff.mp types
  obtain ⟨more, tail, last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨two, right, final⟩ := Option.bind_eq_some_iff.mp tail
  cases final
  cases last
  obtain ⟨t, at_, own⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨t', at', own'⟩ := Option.bind_eq_some_iff.mp right
  rw [ownedTy_some own, ← result] at at_
  rw [ownedTy_some own', ← result] at at'
  refine ⟨r, ys, occ.targs, ty, key, parsed, ?_, sameOperands_mul found.same, type_grows wf' sub at_,
    type_grows wf' sub at'⟩
  rw [← is]
  exact found.mem

/-- Where the caller knows the operation gave a result, the node holds it. -/
theorem row_saved (laws : StateLaws (siteStateSetting src)) (wf : st.WellFormed = true) {name r a b : String}
    {ty : (siteStateSetting src).Ty} (key : (rowKeyParts r).1 = "*")
    (clean : (siteRowFaults (siteStateParams src) rowDerives st r [a, b]).isEmpty = true)
    (formed : (Act.row name r [a, b] ty).formedIn st = true) (runs : Runs st (.row name r [a, b] ty) v w) :
    SavedHere (st.perform (.row name r [a, b] ty)) w
      (st.canon a, st.canon b, (st.perform (.row name r [a, b] ty)).canon name) := by
  have decided : ∀ occ, undecided st r [a, b] occ = false := by
    intro occ
    unfold undecided
    rw [clean]
    simp
  refine ⟨row_node laws wf key clean formed fun occ row rt read selected loud => ?_, ?_⟩
  · obtain ⟨_, _, _, performed⟩ := runs name r [a, b] ty occ row rt rfl read selected loud (decided occ)
    exact performed.result
  · obtain ⟨occ, row, rt, read, selected⟩ := read_of_clean key clean
    have op : Op.mul = occ.op := by
      have spelled := (readOccurrence_spec read).1
      rw [key, FactsExact.spell_mul] at spelled
      injection spelled with inner
      injection inner
    have chosen := selected
    rw [← op] at chosen
    obtain ⟨_, bits, signed, integer⟩ := mul_selected chosen
    have loud : silent occ.op rt = false := by
      rw [← op, integer]
      rfl
    obtain ⟨_, _, z, performed⟩ := runs name r [a, b] ty occ row rt rfl read selected loud (decided occ)
    obtain ⟨_, _, _, _, content⟩ := performed
    exact ⟨z, content⟩

/-! ## The products of an edge -/

/-- The acts of an edge make this product: one of them is its multiplication,
with no fault in the state the site takes it in. -/
def MadeBy (st : SiteState src) (acts : List (Act (siteStateSetting src))) (q : String × String × String) : Prop :=
  ∃ before name r a b ty after, acts = before ++ .row name r [a, b] ty :: after ∧ (rowKeyParts r).1 = "*" ∧
    (siteRowFaults (siteStateParams src) rowDerives (siteActs st before) r [a, b]).isEmpty = true ∧
    q = ((siteActs st before).canon a, (siteActs st before).canon b,
      ((siteActs st before).perform (.row name r [a, b] ty)).canon name)

private theorem input_split {act : Act (siteStateSetting src)} {here : SiteState src} :
    ∀ {acts : List (Act (siteStateSetting src))} {st : SiteState src}, (here, act) ∈ siteActInputs st acts →
      ∃ before after, acts = before ++ act :: after ∧ here = siteActs st before
  | [], _, mem => by
    simp only [siteActInputs] at mem
    cases mem
  | [a], st, mem => by
    simp only [siteActInputs, List.mem_singleton] at mem
    cases mem
    exact ⟨[], [], rfl, rfl⟩
  | a :: b :: rest, st, mem => by
    have mem : (here, act) ∈ (st, a) :: siteActInputs (siteAct st a) (b :: rest) := by
      simpa only [siteActInputs] using mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      exact ⟨[], b :: rest, rfl, rfl⟩
    · obtain ⟨before, after, eq, is⟩ := input_split mem
      exact ⟨a :: before, after, by rw [eq]; rfl, is⟩

theorem made_origin {acts : List (Act (siteStateSetting src))} {made : HeldProducts}
    (mem : q ∈ productsAfter src st acts made) : q ∈ made ∨ MadeBy st acts q := by
  obtain ⟨x, y, z⟩ := q
  rcases after_origin mem with old | ⟨here, name, r, a, b, ty, input, key, clean, eq⟩
  · exact .inl old
  unfold siteInputsFor at input
  obtain ⟨before, after, split, rfl⟩ := input_split input
  refine .inr ⟨before, name, r, a, b, ty,
    after ++ (acts.reverse.takeWhile fun a => !(a matches .row ..)).reverse, ?_, key, clean, eq⟩
  have whole := congrArg List.reverse
    (List.takeWhile_append_dropWhile (p := fun a : Act (siteStateSetting src) => !(a matches .row ..)) (l := acts.reverse))
  rw [List.reverse_append, List.reverse_reverse] at whole
  exact whole.symm.trans ((congrArg (· ++ (acts.reverse.takeWhile fun a => !(a matches .row ..)).reverse) split).trans
    (List.append_assoc before (_ :: after) _))

private theorem covers_less {P : Fact → Prop} {s t : SiteState src} (h : AddsFacts P s t)
    {a : ArrivalAt (siteStateSetting src)} (cover : CoversUnder _ t a v) : CoversUnder _ s a v := by
  have keeps := h.keeps
  obtain ⟨fs, rfl⟩ := h.shape
  obtain ⟨took, place, chooses, roots, facts⟩ := cover
  exact ⟨took, place, chooses, roots, fun f mem => facts f (keeps f mem)⟩

/-- One act keeps each product that held a value before it, and makes one that
does where it is a product's multiplication. -/
private theorem step_saved (laws : StateLaws (siteStateSetting src)) {s : SiteState src}
    {act : Act (siteStateSetting src)} {acts : List (Act (siteStateSetting src))}
    {a b : ArrivalAt (siteStateSetting src)} {prior after_ : SValuation → Prop} (wf : s.WellFormed = true)
    (formed : (taken s act).formedIn s = true) (less : ∀ u, after_ u → FromAct s (taken s act) a b prior u)
    (runs : ∀ v w, CoversUnder _ s a v → KeepsInputs s v w → after_ w →
      CoversUnder _ (s.perform (taken s act)) b w → Runs s act v w)
    (from_ : (∀ v, prior v → CoversUnder _ s a v → SavedHere s v q) ∨ MadeBy s (act :: acts) q) :
    (siteAct s act).WellFormed = true ∧
      ((∀ u, after_ u → CoversUnder _ (siteAct s act) b u → SavedHere (siteAct s act) u q) ∨
        MadeBy (siteAct s act) acts q) := by
  obtain ⟨sub, ordinary⟩ := Identities.perform_ok laws wf formed
  have next := siteAct_wf ordinary (records_formed laws wf formed)
  have inside : ∀ n ∈ (s.perform (taken s act)).nodes, n ∈ (siteAct s act).nodes := by
    rw [siteAct_nodes]
    exact fun _ hn => hn
  refine ⟨next, ?_⟩
  rcases from_ with old | ⟨before, name, r, x, y, ty, after, eq, key, clean, is⟩
  · refine .inl fun u from_ cover => ?_
    obtain ⟨v, batch, input, before, fresh, _, output⟩ := less u from_
    refine (old v input before).kept wf next (fun n hn => inside n (sub n hn)) fun n hn => ?_
    have eq := output.1 n hn
    rw [evalAll_supply v s batch fresh] at eq
    exact eq
  · cases before with
    | nil =>
      injection eq with first _
      refine .inl fun u from_ cover => ?_
      rw [is]
      have raw := covers_less (siteAct_adds s act) cover
      have clean : (siteRowFaults (siteStateParams src) rowDerives s r [x, y]).isEmpty = true := clean
      have same := taken_clean first clean
      obtain ⟨v, batch, _, before, fresh, _, output⟩ := less u from_
      have keeps : KeepsInputs s v u := by
        intro n hn
        have eq := output.1 n hn
        rw [evalAll_supply v s batch fresh] at eq
        exact eq
      have given := runs v u before keeps from_ raw
      subst first
      rw [same] at formed ordinary inside
      exact (row_saved laws wf key clean formed given).kept ordinary next inside fun _ _ => rfl
    | cons first before =>
      injection eq with first' rest'
      subst first'
      exact .inr ⟨before, name, r, x, y, ty, after, rest', key, clean, is⟩

/-- Every product known before the acts or made by one of them holds a value at
each valuation the acts leave. -/
theorem performs_saved (laws : StateLaws (siteStateSetting src)) {acts : List (Act (siteStateSetting src))}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} (run : Performs st acts a b prior out)
    (wf : st.WellFormed = true)
    (from_ : (∀ v, prior v → CoversUnder _ st a v → SavedHere st v q) ∨ MadeBy st acts q) :
    ∀ w, out w → CoversUnder _ (siteActs st acts) b w → SavedHere (siteActs st acts) w q := by
  induction run with
  | nil s a prior =>
    intro w output cover
    rcases from_ with old | ⟨before, _, _, _, _, _, _, eq, _⟩
    · exact old w output cover
    · cases before <;> cases eq
  | cons s act acts a b c prior out formed _ one runs rest ih =>
    obtain ⟨next, more⟩ := step_saved laws wf formed (fun _ h => h) runs from_
    exact ih next more
  | known s act acts a b c prior x value out formed _ _ one runs rest ih =>
    obtain ⟨next, more⟩ := step_saved laws wf formed (fun _ h => h.1) runs from_
    exact ih next more

/-! ## The nodes of a join -/

/-- A join has every node of each of its inputs, of those the basis leaves out
too. -/
theorem join_nodes (laws : StateLaws (siteStateSetting src)) {j : String} {fork : SiteState src}
    {inputs : List (SiteState src)} (formed : joinFormed j fork inputs = true)
    (wfs : ∀ s ∈ inputs, s.WellFormed = true) :
    ∀ s ∈ inputs, ∀ n ∈ s.nodes, n ∈ (join _ j fork inputs).nodes := by
  have hw : ∀ s ∈ inputs, Extend.WF s := fun s hs => Extend.wellFormed_iff.1 (wfs s hs)
  have F := Bounds.formed_of laws formed
  have I := Extend.inputs_of laws formed hw
  obtain ⟨⟨i, first⟩, rest, live⟩ := List.exists_cons_of_ne_nil (JoinStages.liveInputs_ne (σ := siteStateSetting src) F.nonempty)
  obtain ⟨adds, w⟩ := Extend.whole_adds laws F I hw live
  have parts := Extend.join_parts_wf laws w
  have base := (Extend.base_kept F I hw (first := first) (liveInputs _ inputs)).2.2.2.1
  exact fun s hs n hn => parts.1.adds.nodes n (adds.nodes n (base s hs n hn))

#print axioms performs_saved
#print axioms SavedHere.of_same
#print axioms join_nodes

end Kernel.SiteProductProof
