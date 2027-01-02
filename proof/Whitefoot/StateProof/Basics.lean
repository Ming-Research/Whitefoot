module

public import Whitefoot.StateStatements
public import Whitefoot.RelSubstitution
public import Whitefoot.OwnProofs.Store
public import Whitefoot.PartUpdates

/-!
# What part L8's proof pieces share

The lemmas each piece of part L8's proofs may read directly, and the two
statements proved before the pieces: `ContradictoryHasNoArrival` and
`Call6RejectsContradictoryRoute`. The pieces and what each may take of
another are in `research/investigations/spec-redesign/LEAN-L8.md`, "The
pieces of the proofs".

- Contents under a larger state (`content_sub`): where two states are well
  formed and every node of the first is a node of the second, each node of
  the first has one content in both under one valuation. A node's content
  reads only the contents and types of the nodes it reads
  (`evalNode_congr`), and a well-formed state's nodes read only older ones.
- Frames that agree on the roots of the names a clause reads give it one
  truth value (`holds_roots`), part L7's reads lemma for frames that differ
  in their roots; so a fact of a well-formed state means the same in the
  frame of a larger well-formed state (`holds_sub`).
- `holds_stable` and `factsHold_of_agreement` allow storage, history and
  valuation changes while preserving old lookups and observable constants.
  `coversUnder_supply` prepares fresh inputs without disturbing old nodes.
- `projectRange_at` relates logical positions to physical slots.
  `setAt_reads` and `get?_put_apart` give the effects of writes on
  the selected part and on disjoint observations.
- `State.Extends` is reflexive and transitive; under it the facts of the
  larger state hold where those of the smaller do (`factsHold_of_extends`),
  and a contradictory state stays contradictory
  (`contradictory_of_extends`).
- A state that does not name a join has the same contents, conditions and
  choices under two valuations that differ only in what that join took, so
  it covers an arrival exactly where it covers the arrival with that join's
  choice changed (`covers_retook`).
- The point frame of a covered arrival (`pointFrame`): the names a state
  reads, each holding its root's content, between the arrival's stores; the
  state describes it (`coversUnder_models`), so a state that covers an
  arrival describes a frame.
- What the state's small transfers do to its nodes, roots, names and facts
  (`setRoot`, `addFact`, `addNode`, `addValue`, `alias`), and what a fact a
  state gains is (`addFact_mem`, `foldl_facts_mem`, `typeFacts_names`).
- A state that covers an arrival still covers it with a new fact that holds
  in the frame of its values (`coversUnder_addFact`, `coversUnder_addRead`,
  `coversUnder_addMapped`, `coversUnder_foldl`).
- A value's type range: a value of a type lies in its range
  (`inTypeRange_of_typed`), and in the frame of a well-formed state's values
  every type fact of every value holds (`typeFacts_hold`).
- When bindings do not shadow constants, the reads in `valueReads` reaching
  a covered arrival's point frame give `HeldAt` (`heldAt_of_readsHeld`).
- `DerivesSound` gives part L7's `DerivationSound` of the derivation whose
  states pair a state with the reads held (`derivesSound_derivationSound`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-! ## Lists -/

/-- A pair a list's lookup gives is in the list. -/
theorem mem_of_lookup {β : Type} {x : String} {b : β} :
    ∀ (l : List (String × β)), l.lookup x = some b → (x, b) ∈ l
  | [], h => by simp at h
  | (k, c) :: l, h => by
    rw [List.lookup_cons] at h
    cases hb : x == k with
    | true =>
      rw [hb] at h
      have hk : x = k := beq_iff_eq.1 hb
      have hc : c = b := by simpa using h
      subst hk
      subst hc
      exact List.mem_cons_self
    | false =>
      rw [hb] at h
      have h' : l.lookup x = some b := h
      exact List.mem_cons_of_mem _ (mem_of_lookup l h')

theorem lookup_ne_none {β : Type} {x : String} {b : β} :
    ∀ (l : List (String × β)), (x, b) ∈ l → l.lookup x ≠ none
  | [], h => by simp at h
  | (k, c) :: l, h => by
    rw [List.lookup_cons]
    cases hb : x == k with
    | true => simp
    | false =>
      rcases List.mem_cons.1 h with h | h
      · cases h
        simp at hb
      · simpa using lookup_ne_none l h

/-- A member that a test finds first, where a second test names it alone. -/
theorem find_same {α : Type} {l : List α} {p q : α → Bool} {a : α} (hall : (l.find? p).all q = true)
    (hany : l.any p = true) (hq : ∀ b, q b = true → b = a) : a ∈ l := by
  cases hf : l.find? p with
  | none =>
    obtain ⟨b, hb, hp⟩ := List.any_eq_true.1 hany
    exact absurd hp (List.find?_eq_none.1 hf b hb)
  | some b =>
    rw [hf] at hall
    rw [← hq b hall]
    exact List.mem_of_find?_eq_some hf

theorem map_ofNat_inj : ∀ {a b : Option Nat}, a.map Int.ofNat = b.map Int.ofNat → a = b
  | none, none, _ => rfl
  | some a, some b, h => by
    have h' : Int.ofNat a = Int.ofNat b := Option.some.inj h
    rw [Int.ofNat.inj h']
  | none, some _, h => by simp at h
  | some _, none, h => by simp at h

/-- A computation that guards holds what it guards. -/
theorem of_guard_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · unfold guard at h
    rw [ite_eq_right hp] at h
    have h' : (none : Option Unit) = some u := h
    cases h'

/-- An element a list's `l[k]?` gives is in the list. -/
theorem mem_of_getElem? {α : Type} : ∀ (l : List α) (k : Nat) (a : α), l[k]? = some a → a ∈ l
  | [], _, _, h => by simp at h
  | b :: l, 0, a, h => by
    simp at h
    subst h
    exact List.mem_cons_self
  | _ :: l, k + 1, a, h => by
    simp at h
    exact List.mem_cons_of_mem _ (mem_of_getElem? l k a h)

/-- A value `Option.map` gives is the function's value somewhere. -/
theorem option_map_some {α β : Type} (o : Option α) (g : α → β) (b : β) (h : o.map g = some b) :
    ∃ a, g a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, Option.some.inj h⟩

theorem listMapM_congr {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ y ∈ l, f y = g y) → l.mapM f = l.mapM g
  | [], _ => rfl
  | y :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h y List.mem_cons_self,
      listMapM_congr l (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem listFind?_congr {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have ih := listFind?_congr l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.find?_cons, ha, ih]

theorem listAll_congr {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, p a = q a) → l.all p = l.all q
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have ih := listAll_congr l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.all_cons, ha, ih]

/-- A list with no element twice: its head is not in its tail, which has no
element twice. -/
theorem noRepeat_cons {x : String} {xs : List String} (h : noRepeat (x :: xs) = true) :
    x ∉ xs ∧ noRepeat xs = true := by
  have h' : (!xs.contains x && noRepeat xs) = true := h
  cases hc : xs.contains x
  · rw [hc] at h'
    refine ⟨fun hx => ?_, by simpa using h'⟩
    rw [List.contains_iff_mem.mpr hx] at hc
    cases hc
  · rw [hc] at h'
    simp at h'

theorem noRepeat_suffix : ∀ (a : List String) {b : List String}, noRepeat (a ++ b) = true → noRepeat b = true
  | [], _, h => h
  | _ :: a, _, h => noRepeat_suffix a (noRepeat_cons h).2

/-! ## Contents -/

variable {σ : StateSetting}

/-! ## A row's operands -/

theorem operandValue_some {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {x : String}
    {w : Owned} (h : operandValue σ memo tyOf x = some w) :
    contentValue memo x = some w ∧ ∃ ty, tyOf x = some ty ∧ σ.typed w ty = true := by
  unfold operandValue at h
  cases hc : contentValue memo x with
  | none =>
    rw [hc] at h
    cases h
  | some u =>
    rw [hc, Option.filter_some] at h
    split at h
    · next hp =>
      cases h
      cases ht : tyOf x with
      | none =>
        rw [ht] at hp
        cases hp
      | some ty =>
        rw [ht] at hp
        exact ⟨rfl, ty, rfl, hp⟩
    · cases h

theorem operandValue_of {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {x : String}
    {w : Owned} {ty : σ.Ty} (h : contentValue memo x = some w) (ht : tyOf x = some ty)
    (typed : σ.typed w ty = true) : operandValue σ memo tyOf x = some w := by
  unfold operandValue
  rw [h, ht, Option.filter_some]
  exact ite_eq_left typed

/-- The values a row reads are its operands' contents, each of its operand's type. -/
theorem operandValues_some {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} :
    ∀ (xs : List String) (ws : List Owned), xs.mapM (operandValue σ memo tyOf) = some ws →
      xs.mapM (contentValue memo) = some ws ∧ ∀ p ∈ xs.zip ws, operandValue σ memo tyOf p.1 = some p.2
  | [], ws, h => by
    have hw : [] = ws := by simpa using h
    subst hw
    exact ⟨by simp, fun _ m => by cases m⟩
  | x :: xs, ws, h => by
    rw [List.mapM_cons] at h
    cases h1 : operandValue σ memo tyOf x with
    | none => simp [h1] at h
    | some w =>
      cases h2 : xs.mapM (operandValue σ memo tyOf) with
      | none => simp [h1, h2] at h
      | some us =>
        have hw : w :: us = ws := by simpa [h1, h2] using h
        subst hw
        obtain ⟨rest, all⟩ := operandValues_some xs us h2
        refine ⟨by rw [List.mapM_cons, (operandValue_some h1).1, rest]; rfl, fun p m => ?_⟩
        rw [List.zip_cons_cons] at m
        rcases List.mem_cons.1 m with rfl | m
        · exact h1
        · exact all p m

/-- A row's operands have the types its relation reads them at in every state
that gives them the types they had. -/
theorem operandTypes_mono {st T : State σ} {r : String} {args : List String}
    (keeps : ∀ x ∈ args, ∀ ty, st.tyOf x = some ty → T.tyOf x = some ty) (h : st.operandTypes r args = true) :
    T.operandTypes r args = true := by
  have any_kept : ∀ x ∈ args, ∀ p : σ.Ty → Bool, (st.tyOf x).any p = true → (T.tyOf x).any p = true := by
    intro x hx p hp
    cases ht : st.tyOf x with
    | none =>
      rw [ht] at hp
      cases hp
    | some ty =>
      rw [ht] at hp
      rw [keeps x hx ty ht]
      exact hp
  unfold State.operandTypes State.truthOperands State.comparedOperands at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨h.1.imp_right fun ha => List.all_eq_true.2 fun x hx => any_kept x hx _ (List.all_eq_true.1 ha x hx),
    h.2.imp_right fun ha => ?_⟩
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, more⟩⟩⟩
  · rfl
  · rfl
  · have ha : ((st.tyOf a).any fun ty => (st.tyOf b).any (σ.sameTy ty)) = true := ha
    show ((T.tyOf a).any fun ty => (T.tyOf b).any (σ.sameTy ty)) = true
    cases ht : st.tyOf a with
    | none =>
      rw [ht] at ha
      cases ha
    | some ty =>
      rw [ht] at ha
      rw [keeps a (by simp) ty ht]
      exact any_kept b (by simp) (σ.sameTy ty) ha
  · rfl

/-- The parts of `State.WellFormed`. -/
theorem wf_parts {st : State σ} (h : st.WellFormed = true) :
    noRepeat (st.nodes.map (·.name)) = true ∧ readsOlder st.nodes = true ∧
      (∀ n ∈ st.nodes, (σ.constant n.name).isNone = true) ∧
      (∀ f ∈ st.facts, st.readsValues f.stated = true ∧ f.stated.scoped = true) := by
  simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem ne_of_noRepeat {m k : SNode σ} {rest : List (SNode σ)} (h : m.name ∉ rest.map (·.name))
    (hk : k ∈ rest) : k.name ≠ m.name :=
  fun he => h (List.mem_map.2 ⟨k, hk, he⟩)

theorem readsOlder_cons {n : SNode σ} {older : List (SNode σ)} (h : readsOlder (n :: older) = true) :
    (∀ y ∈ n.reads, ∃ m ∈ older, m.name = y) ∧ readsOlder older = true := by
  have h' : (n.reads.all (fun y => older.any (·.name == y)) && readsOlder older) = true := h
  rw [Bool.and_eq_true] at h'
  refine ⟨fun y hy => ?_, h'.2⟩
  have hy' := List.all_eq_true.1 h'.1 y hy
  obtain ⟨m, hm, he⟩ := List.any_eq_true.1 hy'
  exact ⟨m, hm, beq_iff_eq.1 he⟩

theorem readsOlder_suffix : ∀ (new : List (SNode σ)) {ns : List (SNode σ)}, readsOlder (new ++ ns) = true →
    readsOlder ns = true
  | [], _, h => h
  | _ :: new, _, h => readsOlder_suffix new (readsOlder_cons h).2

theorem readsOlder_mem : ∀ (ns : List (SNode σ)), readsOlder ns = true →
    ∀ n ∈ ns, ∀ y ∈ n.reads, ∃ m ∈ ns, m.name = y
  | [], _, n, hn, _, _ => by cases hn
  | k :: ns, h, n, hn, y, hy => by
    obtain ⟨hk, hrest⟩ := readsOlder_cons h
    rcases List.mem_cons.1 hn with he | hn'
    · rw [he] at hy
      obtain ⟨m, hm, hme⟩ := hk y hy
      exact ⟨m, List.mem_cons_of_mem _ hm, hme⟩
    · obtain ⟨m, hm, hme⟩ := readsOlder_mem ns hrest n hn' y hy
      exact ⟨m, List.mem_cons_of_mem _ hm, hme⟩

theorem contentIn_cons_self (k : String) (e : Option Held) (memo : List (String × Option Held)) :
    contentIn ((k, e) :: memo) k = e := by
  unfold contentIn
  rw [List.lookup_cons, beq_iff_eq.2 (rfl : k = k)]
  all_goals rfl

theorem contentIn_cons_ne {k y : String} (e : Option Held) (memo : List (String × Option Held))
    (h : y ≠ k) : contentIn ((k, e) :: memo) y = contentIn memo y := by
  have hb : (y == k) = false := by simpa using h
  unfold contentIn
  simp only [List.lookup_cons, hb]

/-- A path's machine path and type read only the integers of its subscripts. -/
theorem walkPath_congr {idx idx' : String → Option Int} :
    ∀ (w : Owned) (ty : σ.Ty) (path : SPath), (∀ x ∈ path.subscripts, idx x = idx' x) →
      walkPath σ idx w ty path = walkPath σ idx' w ty path
  | _, _, [], _ => rfl
  | w, ty, .field f :: rest, h => by
    have hs : SPath.subscripts (SStep.field f :: rest) = SPath.subscripts rest := rfl
    rw [hs] at h
    have ih : ∀ w' ty', walkPath σ idx w' ty' rest = walkPath σ idx' w' ty' rest :=
      fun w' ty' => walkPath_congr w' ty' rest h
    simp only [walkPath, ih]
  | w, ty, .payload vn f :: rest, h => by
    have hs : SPath.subscripts (SStep.payload vn f :: rest) = SPath.subscripts rest := rfl
    rw [hs] at h
    have ih : ∀ w' ty', walkPath σ idx w' ty' rest = walkPath σ idx' w' ty' rest :=
      fun w' ty' => walkPath_congr w' ty' rest h
    simp only [walkPath, ih]
  | w, ty, .index x :: rest, h => by
    have hs : SPath.subscripts (SStep.index x :: rest) = x :: SPath.subscripts rest := rfl
    rw [hs] at h
    have hx : idx x = idx' x := h x List.mem_cons_self
    have ih : ∀ w' ty', walkPath σ idx w' ty' rest = walkPath σ idx' w' ty' rest :=
      fun w' ty' => walkPath_congr w' ty' rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [walkPath, hx, ih]

theorem address_congr {idx idx' : String → Option Int} (src : RangeSource)
    (b : Option Place) (parent cap : Option Held) (ty : Option σ.Ty)
    (version : Option Owned) (path : SPath) (h : ∀ x ∈ path.subscripts, idx x = idx' x) :
    src.address σ idx b parent cap ty version path =
    src.address σ idx' b parent cap ty version path := by
  have whole : ∀ w t, walkPath σ idx w t path = walkPath σ idx' w t path := fun w t => walkPath_congr w t path h
  have elements : src.elementAddress σ idx b parent cap ty version path =
      src.elementAddress σ idx' b parent cap ty version path := by
    cases path with
    | nil => rfl
    | cons step rest =>
      cases step with
      | index x =>
        change ∀ y ∈ x :: SPath.subscripts rest, idx y = idx' y at h
        have hx := h x List.mem_cons_self
        have hw : ∀ w t, walkPath σ idx w t rest = walkPath σ idx' w t rest :=
          fun w t => walkPath_congr w t rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp only [RangeSource.elementAddress, hx, hw]
      | _ => rfl
  unfold RangeSource.address
  split
  · simp only [RangeSource.placeAddress, whole]
  · exact elements

/-- A range's address and the part its version's path ends at. -/
theorem rangeAddress_spec {st : State σ} {v : SValuation} {src : RangeSource} {path : SPath} {p : Place} {q : Path}
    (h : rangeAddress σ st v src path = some (p, q)) :
    src.address σ (contentIndex (evalAll σ v st)) (v.place src.root) (src.projection.bind (contentIn (evalAll σ v st)))
        (contentIn (evalAll σ v st) src.ref) (st.tyOf src.ref)
        ((st.rootVer src.root).bind (contentValue (evalAll σ v st))) path = some (p, q) ∧
      ((st.rootVer src.root).bind (contentValue (evalAll σ v st))).any (·.partAt q) = true := by
  unfold rangeAddress at h
  obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  split at h2
  · next hp =>
    cases h2
    exact ⟨h1, hp⟩
  · cases h2

theorem parent_congr {memo memo' : List (String × Option Held)} (p : Option String)
    (h : ∀ x ∈ p.toList, contentIn memo x = contentIn memo' x) :
    p.bind (contentIn memo) = p.bind (contentIn memo') := by
  cases p with
  | none => rfl
  | some x => exact h x List.mem_cons_self

theorem choiceHolds_congr {memo memo' : List (String × Option Held)} (c : Option TargetChoice)
    (h : ∀ x ∈ choiceReads c, contentIn memo x = contentIn memo' x) :
    choiceHolds memo c = choiceHolds memo' c := by
  cases c with
  | none => rfl
  | some c => simp only [choiceHolds, h c (by simp [choiceReads])]

theorem activeChoice_congr {v v' : SValuation} {memo memo' : List (String × Option Held)}
    (ts : List RefTarget) (h : ∀ t ∈ ts, t.selected v memo = t.selected v' memo') :
    activeChoice v memo ts = activeChoice v' memo' ts := by
  have eq : ts.filter (RefTarget.selected v memo) = ts.filter (RefTarget.selected v' memo') :=
    List.filter_congr h
  unfold activeChoice
  rw [eq]

theorem readContent_congr {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (ver : String) (path : SPath)
    (hm : ∀ x ∈ ver :: path.subscripts, contentIn memo x = contentIn memo' x)
    (ht : tyOf ver = tyOf' ver) :
    readContent σ memo tyOf ver path = readContent σ memo' tyOf' ver path := by
  have h := hm ver List.mem_cons_self
  have hv : contentValue memo ver = contentValue memo' ver := by unfold contentValue; rw [h]
  have hw : ∀ w ty, walkPath σ (contentIndex memo) w ty path = walkPath σ (contentIndex memo') w ty path := by
    intro w ty
    apply walkPath_congr
    intro x hx
    unfold contentIndex contentValue
    rw [hm x (List.mem_cons_of_mem _ hx)]
  unfold readContent
  split <;> simp only [h, hv, ht, hw]

theorem rangeRead_congr (v : SValuation) {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (src : RangeSource) (ver : String) (path mapPath : SPath)
    (hver : contentIn memo ver = contentIn memo' ver)
    (hsrc : ∀ x ∈ src.operands, contentIn memo x = contentIn memo' x)
    (hsub : ∀ x ∈ path.subscripts, contentIn memo x = contentIn memo' x) (ht : tyOf src.ref = tyOf' src.ref)
    (hrt : tyOf ver = tyOf' ver) :
    src.read σ v memo tyOf ver path mapPath = src.read σ v memo' tyOf' ver path mapPath := by
  have h1 : contentValue memo ver = contentValue memo' ver := by unfold contentValue; rw [hver]
  have h2 := hsrc src.ref List.mem_cons_self
  have hp := parent_congr (memo := memo) (memo' := memo') src.projection
    (fun x hx => hsrc x (List.mem_cons_of_mem _ hx))
  have ha := fun b parent cap ty w => address_congr (σ := σ) src b parent cap ty w path
    (idx := contentIndex memo) (idx' := contentIndex memo')
    (fun x hx => by unfold contentIndex contentValue; rw [hsub x hx])
  simp only [RangeSource.read, h1, h2, ht, hp, ha, hrt]

/-- What a read through a reference gives depends on the places of a
valuation only at the roots of its range sources. -/
theorem refRead_place {v v' : SValuation} (htook : v'.took = v.took) (nm : String) (ty : σ.Ty) (reads : List RefRead)
    (selection : RefSelection) (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty)
    (hp : ∀ r ∈ reads, ∀ src, r.source = some src → v'.place src.root = v.place src.root) :
    nodeContent σ v' memo tyOf ⟨nm, .val (.refRead reads selection), ty⟩ =
      nodeContent σ v memo tyOf ⟨nm, .val (.refRead reads selection), ty⟩ := by
  have hs : ∀ origin, RefRead.selected origin v' memo = RefRead.selected origin v memo := by
    intro origin
    funext r
    simp only [RefRead.selected, RefTarget.selected, SValuation.holds, htook]
  cases hf : reads.filter (RefRead.selected (selection.origin v.took) v memo) with
  | nil => simp only [nodeContent, htook, hs, hf]
  | cons r tail =>
    cases tail with
    | cons _ _ => simp only [nodeContent, htook, hs, hf]
    | nil =>
      have hm : r ∈ reads.filter (RefRead.selected (selection.origin v.took) v memo) := by simp [hf]
      have hc : r.content σ v' memo tyOf = r.content σ v memo tyOf := by
        unfold RefRead.content
        cases hsrc : r.source with
        | none => rfl
        | some src => simp only [RangeSource.read, hp r (List.mem_filter.1 hm).1 src hsrc]
      simp only [nodeContent, htook, hs, hf, hc]

/-! ## What a table row gives a call -/

theorem table_operand_mem {c : TableCall} {x : String} (h : .value x ∈ c.operands) : x ∈ c.reads :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨.value x, h, List.mem_cons_self⟩)

theorem table_target_mem {c : TableCall} {ts : List TableTarget} {t : TableTarget} (h : .ref ts ∈ c.operands)
    (ht : t ∈ ts) : t ∈ c.targets :=
  List.mem_flatMap.2 ⟨.ref ts, h, ht⟩

theorem table_target_reads {c : TableCall} {t : TableTarget} (h : t ∈ c.targets) : ∀ x ∈ t.reads, x ∈ c.reads :=
  fun _ hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨t, h, hx⟩)

/-- The place a target names is one where the names it is read through, its
condition and its root's place are. -/
theorem tablePlace_congr {v v' : SValuation} {memo memo' : List (String × Option Held)} (t : TableTarget)
    (hm : ∀ x ∈ t.reads, contentIn memo x = contentIn memo' x)
    (hc : v.holds t.target.cond = v'.holds t.target.cond) (hp : v.place t.src.root = v'.place t.src.root) :
    t.place v memo = t.place v' memo' := by
  have hs : t.target.selected v memo = t.target.selected v' memo' := by
    unfold RefTarget.selected
    rw [hc, choiceHolds_congr (memo := memo) (memo' := memo') t.target.choice
      (fun x hx => hm x (by simp [TableTarget.reads, hx]))]
  have hr : contentIn memo t.src.ref = contentIn memo' t.src.ref := hm _ (by simp [TableTarget.reads])
  have hj := parent_congr (memo := memo) (memo' := memo') t.src.projection
    (fun x hx => hm x (by simp only [TableTarget.reads, List.mem_cons, List.mem_append]; exact .inr (.inr (.inl hx))))
  unfold TableTarget.place
  rw [hs, hr, hj, hp]

theorem tableTarget_congr {v v' : SValuation} {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (t : TableTarget)
    (hm : ∀ x ∈ t.reads, contentIn memo x = contentIn memo' x) (ht : ∀ x ∈ t.reads, tyOf x = tyOf' x)
    (hc : v.holds t.target.cond = v'.holds t.target.cond) (hp : v.place t.src.root = v'.place t.src.root) :
    t.operand σ v memo tyOf = t.operand σ v' memo' tyOf' := by
  have hb : contentValue memo t.before = contentValue memo' t.before := by
    unfold contentValue
    rw [hm t.before (by simp [TableTarget.reads])]
  unfold TableTarget.operand
  rw [tablePlace_congr t hm hc hp, hb, ht t.src.ref (by simp [TableTarget.reads])]

theorem listFindSome?_congr {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a List.mem_cons_self,
      listFindSome?_congr l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- What a row gives a call reads only the contents and the types of the
names its operands are read through, each target's condition and the place of
its root. -/
theorem tableGives_congr {v v' : SValuation} {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (c : TableCall)
    (hm : ∀ x ∈ c.reads, contentIn memo x = contentIn memo' x) (ht : ∀ x ∈ c.reads, tyOf x = tyOf' x)
    (hc : ∀ t ∈ c.targets, v.holds t.target.cond = v'.holds t.target.cond)
    (hp : ∀ t ∈ c.targets, v.place t.src.root = v'.place t.src.root) :
    c.gives σ v memo tyOf = c.gives σ v' memo' tyOf' := by
  unfold TableCall.gives
  rw [listMapM_congr c.operands (g := TableOperand.operand σ v' memo' tyOf')]
  intro o ho
  cases o with
  | value x =>
    have hx := table_operand_mem ho
    have hw : contentValue memo x = contentValue memo' x := by
      unfold contentValue
      rw [hm x hx]
    simp only [TableOperand.operand, hw, ht x hx]
  | ref ts =>
    simp only [TableOperand.operand]
    apply listFindSome?_congr
    intro t htm
    have hct := table_target_mem ho htm
    exact tableTarget_congr t (fun x hx => hm x (table_target_reads hct x hx))
      (fun x hx => ht x (table_target_reads hct x hx)) (hc t hct) (hp t hct)

theorem tablePuts_congr {v v' : SValuation} {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (c : TableCall) (k : Nat) (t : TableTarget)
    (hm : ∀ x ∈ c.reads, contentIn memo x = contentIn memo' x) (ht : ∀ x ∈ c.reads, tyOf x = tyOf' x)
    (hc : ∀ t ∈ c.targets, v.holds t.target.cond = v'.holds t.target.cond)
    (hp : ∀ t ∈ c.targets, v.place t.src.root = v'.place t.src.root)
    (hmt : ∀ x ∈ t.reads, contentIn memo x = contentIn memo' x)
    (hct : v.holds t.target.cond = v'.holds t.target.cond) (hpt : v.place t.src.root = v'.place t.src.root) :
    c.puts σ v memo tyOf k t = c.puts σ v' memo' tyOf' k t := by
  funext old
  unfold TableCall.puts
  rw [tableGives_congr c hm ht hc hp, tablePlace_congr t hmt hct hpt]

theorem tablePicks_congr {v v' : SValuation} {memo memo' : List (String × Option Held)} (c : TableCall)
    (hm : ∀ x ∈ c.reads, contentIn memo x = contentIn memo' x)
    (hc : ∀ t ∈ c.targets, v.holds t.target.cond = v'.holds t.target.cond) :
    c.operands.all (TableOperand.picksOne v memo) = c.operands.all (TableOperand.picksOne v' memo') := by
  have each : ∀ o ∈ c.operands, TableOperand.picksOne v memo o = TableOperand.picksOne v' memo' o := by
    intro o ho
    cases o with
    | value x => rfl
    | ref ts =>
      have same : ts.filter (fun t => t.target.selected v memo) = ts.filter fun t => t.target.selected v' memo' :=
        List.filter_congr fun t htm => by
          have hct := table_target_mem ho htm
          unfold RefTarget.selected
          rw [hc t hct, choiceHolds_congr t.target.choice fun x hx =>
            hm x (table_target_reads hct x (by simp [TableTarget.reads, hx]))]
      simp only [TableOperand.picksOne, same]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h o ho
    rw [← each o ho]
    exact h o ho
  · intro h o ho
    rw [each o ho]
    exact h o ho

theorem tableLacks_congr {v v' : SValuation} {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (c : TableCall) (k : Nat) (t : TableTarget)
    (hm : ∀ x ∈ c.reads, contentIn memo x = contentIn memo' x) (ht : ∀ x ∈ c.reads, tyOf x = tyOf' x)
    (hc : ∀ t ∈ c.targets, v.holds t.target.cond = v'.holds t.target.cond)
    (hp : ∀ t ∈ c.targets, v.place t.src.root = v'.place t.src.root)
    (hmt : ∀ x ∈ t.reads, contentIn memo x = contentIn memo' x)
    (htt : ∀ x ∈ t.reads, tyOf x = tyOf' x) (hct : v.holds t.target.cond = v'.holds t.target.cond)
    (hpt : v.place t.src.root = v'.place t.src.root) :
    c.lacks σ v memo tyOf k t = c.lacks σ v' memo' tyOf' k t := by
  have hs : t.target.selected v memo = t.target.selected v' memo' := by
    unfold RefTarget.selected
    rw [hct, choiceHolds_congr t.target.choice fun x hx => hmt x (by simp [TableTarget.reads, hx])]
  have hr : contentIn memo t.src.ref = contentIn memo' t.src.ref := hmt _ (by simp [TableTarget.reads])
  have hj := parent_congr (memo := memo) (memo' := memo') t.src.projection
    (fun x hx => hmt x (by simp only [TableTarget.reads, List.mem_cons, List.mem_append]; exact .inr (.inr (.inl hx))))
  have hb : contentValue memo t.before = contentValue memo' t.before := by
    unfold contentValue
    rw [hmt t.before (by simp [TableTarget.reads])]
  unfold TableCall.lacks
  rw [tablePicks_congr c hm hc, tableGives_congr c hm ht hc hp, tablePlace_congr t hmt hct hpt, hs, hr, hj, hb, hpt,
    htt t.src.ref (by simp [TableTarget.reads]), htt t.before (by simp [TableTarget.reads])]

/-- Where a row's version has an owned value it is the window's, or the older
version's. -/
theorem stored_taken {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {name old : String} {call : TableCall} {k : Nat} {t : TableTarget} {ty : σ.Ty} {w : Owned}
    (h : nodeContent σ v memo tyOf ⟨name, .ver (.stored old call k t), ty⟩ = some (.owned w)) :
    (match (contentValue memo old).bind (call.puts σ v memo tyOf k t) with
      | some w => some (Held.owned w)
      | none => contentIn memo old) = some (.owned w) := by
  simp only [nodeContent] at h
  split at h
  · cases h
  · exact h

/-- Where the version an entry of a call's row makes has content, it is the
entry's, and the reference's locations name what it holds. -/
theorem region_taken {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {name old before : String} {src : RangeSource} {row : RowRegion} {ty : σ.Ty} {c : Held}
    (h : nodeContent σ v memo tyOf ⟨name, .ver (.region old before src row), ty⟩ = some c) :
    src.within σ (v.place src.root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref) (tyOf src.ref)
        (tyOf before) (contentValue memo before) = true ∧
      src.applyRegion σ row (row.positions.map fun x => (x, contentIndex memo x))
        (v.place src.root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref)
        (tyOf src.ref) (contentValue memo before) (contentValue memo old) (v.own name) = some c := by
  simp only [nodeContent] at h
  split at h
  · next hin => exact ⟨hin, h⟩
  · cases h

theorem afterPath_congr {idx idx' : String → Option Int} : ∀ (path : SPath) (ty : σ.Ty) (q : Path),
    (∀ x ∈ path.subscripts, idx x = idx' x) → afterPath σ idx ty path q = afterPath σ idx' ty path q
  | [], _, _, _ => rfl
  | .field f :: rest, ty, q, h => by
    have ih := fun el q' => afterPath_congr rest el q' h
    simp only [afterPath]
    split
    · rw [ih]
    · rfl
  | .payload vn f :: rest, ty, q, h => by
    have ih := fun el q' => afterPath_congr rest el q' h
    simp only [afterPath]
    split
    · rw [ih]
    · rfl
  | .index x :: rest, ty, q, h => by
    have ih := fun el q' => afterPath_congr rest el q' fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [afterPath]
    split
    · rw [ih, h x List.mem_cons_self]
    · rfl

/-- What is left of a place below a target's path reads only the integers of
the path's subscripts. -/
theorem past_congr {idx idx' : String → Option Int} (t : RefTarget)
    (h : ∀ x ∈ t.path.subscripts, idx x = idx' x) (base : Option Place) (parent : Option Held) (ty : Option σ.Ty)
    (p : Place) : t.past σ idx base parent ty p = t.past σ idx' base parent ty p := by
  have hs : t.start σ idx base parent ty = t.start σ idx' base parent ty := by
    unfold RefTarget.start
    split
    · rfl
    · split
      · next hpath _ =>
        have h' := h
        rw [hpath] at h'
        rw [h' _ List.mem_cons_self]
      · rfl
  have hsub : ∀ b el path, t.start σ idx' base parent ty = some (b, el, path) →
      ∀ x ∈ path.subscripts, x ∈ t.path.subscripts := by
    intro b el path hst x hx
    unfold RefTarget.start at hst
    split at hst
    · split at hst
      · cases hst
        exact hx
      · cases hst
    · split at hst
      · next hpath _ =>
        split at hst
        · split at hst
          · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 hst
            cases he
            rw [hpath]
            exact List.mem_cons_of_mem _ hx
          · cases hst
        · cases hst
      · cases hst
  unfold RefTarget.past
  rw [hs]
  split
  · next b el path hst =>
    rw [afterPath_congr path el _ fun x hx => h x (hsub b el path hst x hx)]
  · rfl

/-- Whether a reference's content fits its target reads only the target's root
place, the contents of the names the target reads and its version's type. -/
theorem fits_congr {v v' : SValuation} {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (t : RefTarget) (hp : v.place t.root = v'.place t.root)
    (hm : ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands), contentIn memo y = contentIn memo' y)
    (ht : ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands), tyOf y = tyOf' y) (h : Held) : t.fits σ v memo tyOf h = t.fits σ v' memo' tyOf' h := by
  have hi : ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands), contentIndex memo y = contentIndex memo' y :=
    fun y hy => by
      unfold contentIndex contentValue
      rw [hm y hy]
  have hpr := parent_congr (memo := memo) (memo' := memo') t.projection fun x hx =>
    hm x (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_right _ hx))))
  have hver : contentValue memo t.ver = contentValue memo' t.ver := by
    unfold contentValue
    rw [hm t.ver List.mem_cons_self]
  have hchoice : t.choice.bind tyOf = t.choice.bind tyOf' := by
    cases hc : t.choice with
    | none => rfl
    | some c =>
      exact ht c (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
        (by simp [choiceReads, hc]))))
  have hpast : t.past σ (contentIndex memo) = t.past σ (contentIndex memo') := by
    funext base parent ty p
    exact past_congr t (fun x hx => hi x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) base parent ty p
  have hs : t.slotAt σ (contentIndex memo) = t.slotAt σ (contentIndex memo') := by
    funext base parent ty p
    unfold RefTarget.slotAt
    rw [hpast]
  have hl : t.leadsTo σ (contentIndex memo) = t.leadsTo σ (contentIndex memo') := by
    funext base parent ty p
    unfold RefTarget.leadsTo
    rw [hpast]
  have hin : t.inSlot σ (contentIndex memo) = t.inSlot σ (contentIndex memo') := by
    funext base parent ty p
    unfold RefTarget.inSlot
    rw [hpast]
  have hst : t.startsAt σ (contentIndex memo) = t.startsAt σ (contentIndex memo') := by
    funext base parent ty b
    unfold RefTarget.startsAt
    rw [hpast]
  have hled : t.led σ (contentIndex memo) = t.led σ (contentIndex memo') := by
    funext base w ty p
    have hw : ∀ w ty, walkPath σ (contentIndex memo) w ty t.path = walkPath σ (contentIndex memo') w ty t.path :=
      fun w ty => walkPath_congr w ty t.path fun x hx =>
        hi x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    unfold RefTarget.led
    simp only [hw]
  have hop : ∀ y ∈ t.capture.operands, y ∈ t.ver :: (t.path.subscripts ++ t.operands) := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy)))
  unfold RefTarget.fits
  dsimp only
  rw [hp, hpr, ht t.ver List.mem_cons_self, hs, hl, hin, hst, hled, hver, hchoice]
  cases hcap : t.capture with
  | interval mode l u parent =>
    rw [hcap] at hop
    have h1 := hi l (hop l (by simp [Capture.operands, Capture.positions]))
    have h2 := hi u (hop u (by simp [Capture.operands, Capture.positions]))
    cases h with
    | range b es ks =>
      cases parent with
      | none =>
        dsimp only
        rw [h1, h2]
      | some ref =>
        have h3 := hm ref (hop ref (by simp [Capture.operands, Capture.parent?]))
        dsimp only
        rw [h1, h2, h3]
    | _ => cases parent <;> rfl
  | page i | segment i =>
    rw [hcap] at hop
    have hx := hi i (hop i (by simp [Capture.operands, Capture.positions]))
    cases h with
    | range => dsimp only; rw [hx]
    | _ => rfl
  | entries map set =>
    rw [hcap] at hop
    have h1 := hm map (hop map (by simp [Capture.operands, Capture.parent?]))
    have h2 := hm set (hop set (by simp [Capture.operands, Capture.positions]))
    cases h with
    | range b es ks =>
      dsimp only
      rw [h1, h2]
    | _ => rfl
  | _ => cases h <;> rfl

/-- What a target gives a reference reads only the place of the target's root,
the reference's own value, and the contents and types of the names the target
reads. -/
theorem given_congr {v v' : SValuation} {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (t : RefTarget) {name : String} (hp : v.place t.root = v'.place t.root)
    (ho : v.own name = v'.own name)
    (hm : ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands), contentIn memo y = contentIn memo' y)
    (ht : ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands), tyOf y = tyOf' y) :
    t.given σ v memo tyOf name = t.given σ v' memo' tyOf' name := by
  have hf := fits_congr (σ := σ) t hp hm ht
  have hv : ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands), contentValue memo y = contentValue memo' y :=
    fun y hy => by
      unfold contentValue
      rw [hm y hy]
  have hi : ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands), contentIndex memo y = contentIndex memo' y :=
    fun y hy => by
      unfold contentIndex
      rw [hv y hy]
  have h3 := hv t.ver List.mem_cons_self
  have hop : ∀ y ∈ t.operands, y ∈ t.ver :: (t.path.subscripts ++ t.operands) := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ hy)
  have hsub : ∀ y ∈ t.path.subscripts, y ∈ t.ver :: (t.path.subscripts ++ t.operands) := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_left _ hy)
  cases hrun : t.capture.isRun with
  | true => simp only [RefTarget.given, hrun, ↓reduceIte, ho, hf]
  | false =>
  cases hcp : t.capture with
  | element par below =>
    have mem : ∀ y ∈ below.subscripts ++ [par], y ∈ t.ver :: (t.path.subscripts ++ t.operands) := fun y hy =>
      hop y (by
        unfold RefTarget.operands
        rw [hcp]
        exact List.mem_append_left _ (List.mem_append_left _ hy))
    have hc := hm par (mem par (List.mem_append_right _ List.mem_cons_self))
    have hty := ht par (mem par (List.mem_append_right _ List.mem_cons_self))
    have hpr := parent_congr (memo := memo) (memo' := memo') t.projection
      (fun x hx => hm x (hop x (List.mem_append_left _ (List.mem_append_right _ hx))))
    have ha := fun (src : RangeSource) b parent cap ty w =>
      address_congr (σ := σ) src b parent cap ty w below
        (idx := contentIndex memo) (idx' := contentIndex memo')
        (fun x hx => hi x (mem x (List.mem_append_left _ hx)))
    have hne : (Capture.element par below != .plain) = true := by simp
    rw [hcp] at hrun
    simp only [RefTarget.given, hcp, hrun, hne, Capture.isSaved, Bool.false_eq_true, ↓reduceIte, Capture.source,
      Capture.below, hp, hc, hty, hpr, h3, ha, ht t.ver List.mem_cons_self]
  | plain =>
    have hpl : (Capture.plain != .plain) = false := rfl
    rw [hcp] at hrun
    cases hpj : t.projection with
    | none =>
      have h2 := ht t.ver List.mem_cons_self
      have hw : ∀ w ty, walkPath σ (contentIndex memo) w ty t.path = walkPath σ (contentIndex memo') w ty t.path :=
        fun w ty => walkPath_congr w ty t.path fun x hx => hi x (hsub x hx)
      simp only [RefTarget.given, hcp, hrun, hpl, Capture.isSaved, Bool.false_eq_true, ↓reduceIte, hpj, hp, ho, h2,
        h3, hw]
    | some ref =>
      have mem := hop ref (List.mem_append_left _ (List.mem_append_right _ (by rw [hpj]; exact List.mem_cons_self)))
      have hc := hm ref mem
      have hty := ht ref mem
      have ha := fun (src : RangeSource) b parent cap ty w =>
        address_congr (σ := σ) src b parent cap ty w t.path
          (idx := contentIndex memo) (idx' := contentIndex memo') (fun x hx => hi x (hsub x hx))
      simp only [RefTarget.given, hcp, hrun, hpl, Capture.isSaved, Bool.false_eq_true, ↓reduceIte, hpj, hp, hc, hty,
        h3, ha]
  | saved _ =>
    have hsv : t.capture.isSaved = true := by rw [hcp]; rfl
    simp only [RefTarget.given, hrun, hsv, Bool.false_eq_true, ↓reduceIte, ho, hf]
  | _ => rw [hcp] at hrun; cases hrun

/-- The target a reference or a summary selects, and what each target gives,
read only the contents and the types of the names the targets read. -/
theorem targets_congr (v : SValuation) {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (ts : List RefTarget) (name : String)
    (hm : ∀ y ∈ ts.flatMap fun t => t.ver :: (t.path.subscripts ++ t.operands), contentIn memo y = contentIn memo' y)
    (ht : ∀ y ∈ ts.flatMap fun t => t.ver :: (t.path.subscripts ++ t.operands), tyOf y = tyOf' y) :
    ts.find? (RefTarget.selected v memo) = ts.find? (RefTarget.selected v memo') ∧
      activeChoice v memo ts = activeChoice v memo' ts ∧
      ∀ t ∈ ts, t.given σ v memo tyOf name = t.given σ v memo' tyOf' name := by
  have hs : ∀ t ∈ ts, t.selected v memo = t.selected v memo' := by
    intro t ht
    unfold RefTarget.selected
    rw [choiceHolds_congr (memo := memo) (memo' := memo') t.choice (fun x hx =>
      hm x (List.mem_flatMap.2 ⟨t, ht, by simp [RefTarget.operands, hx]⟩))]
  exact ⟨listFind?_congr ts hs, activeChoice_congr ts hs, fun t h =>
    given_congr t rfl rfl (fun y hy => hm y (List.mem_flatMap.2 ⟨t, h, hy⟩))
      (fun y hy => ht y (List.mem_flatMap.2 ⟨t, h, hy⟩))⟩

/-- What a node's definition gives it reads only the contents and the types
of the nodes it reads. -/
theorem nodeContent_congr (v : SValuation) {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (n : SNode σ)
    (hm : ∀ y ∈ n.reads, contentIn memo y = contentIn memo' y)
    (ht : ∀ y ∈ n.reads, tyOf y = tyOf' y) :
    nodeContent σ v memo tyOf n = nodeContent σ v memo' tyOf' n := by
  have hv : ∀ y ∈ n.reads, contentValue memo y = contentValue memo' y := fun y hy => by
    unfold contentValue
    rw [hm y hy]
  have hi : ∀ y ∈ n.reads, contentIndex memo y = contentIndex memo' y := fun y hy => by
    unfold contentIndex
    rw [hv y hy]
  obtain ⟨nm, kind, ty⟩ := n
  cases kind with
  | val sv =>
    cases sv with
    | own => rfl
    | checkedMeasure x y m =>
      have hx : x ∈ (⟨nm, .val (.checkedMeasure x y m), ty⟩ : SNode σ).reads := by simp [SNode.reads]
      have hy : y ∈ (⟨nm, .val (.checkedMeasure x y m), ty⟩ : SNode σ).reads := by simp [SNode.reads]
      simp only [nodeContent, hv x hx, hv y hy, ht y hy]
    | guarded ts src =>
      change ∀ x ∈ (ts.flatMap fun t => choiceReads t.choice) ++ src.toList,
        contentIn memo x = contentIn memo' x at hm
      have hc : activeChoice v memo ts = activeChoice v memo' ts := by
        apply activeChoice_congr
        intro t ht
        unfold RefTarget.selected
        rw [choiceHolds_congr (memo := memo) (memo' := memo') t.choice (fun x hx =>
          hm x (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, hx⟩)))]
      cases src with
      | none => simp only [nodeContent, hc]
      | some x => simp only [nodeContent, hc, hm x (by simp)]
    | lit w => rfl
    | row r args =>
      have hr : (⟨nm, .val (.row r args), ty⟩ : SNode σ).reads = args := rfl
      rw [hr] at hv ht
      have hargs : args.mapM (operandValue σ memo tyOf) = args.mapM (operandValue σ memo' tyOf') :=
        listMapM_congr args fun y hy => by
          unfold operandValue
          rw [hv y hy, ht y hy]
      simp only [nodeContent, hargs]
    | construct tag fields =>
      have hr : (⟨nm, .val (.construct tag fields), ty⟩ : SNode σ).reads = fields.map (·.2) := rfl
      rw [hr] at hv
      have hfields : (fields.map (·.2)).mapM (contentValue memo) = (fields.map (·.2)).mapM (contentValue memo') :=
        listMapM_congr _ hv
      simp only [nodeContent, hfields]
    | read ver path =>
      have hr : (⟨nm, .val (.read ver path), ty⟩ : SNode σ).reads = ver :: path.subscripts := rfl
      rw [hr] at hm ht
      exact readContent_congr ver path hm (ht ver List.mem_cons_self)
    | refRead reads selection =>
      change ∀ x ∈ reads.flatMap RefRead.operands, contentIn memo x = contentIn memo' x at hm
      change ∀ x ∈ reads.flatMap RefRead.operands, tyOf x = tyOf' x at ht
      have hs : reads.filter (RefRead.selected (selection.origin v.took) v memo) =
          reads.filter (RefRead.selected (selection.origin v.took) v memo') := by
        apply List.filter_congr
        intro r hr
        unfold RefRead.selected RefTarget.selected
        rw [choiceHolds_congr (memo := memo) (memo' := memo') r.target.choice (fun x hx =>
          hm x (List.mem_flatMap.2 ⟨r, hr, by simp [RefRead.operands, hx]⟩))]
      cases hf : reads.filter (RefRead.selected (selection.origin v.took) v memo) with
      | nil => simp only [nodeContent, ← hs, hf]
      | cons r tail =>
        cases tail with
        | cons _ _ => simp only [nodeContent, ← hs, hf]
        | nil =>
          have hm' : r ∈ reads.filter (RefRead.selected (selection.origin v.took) v memo) := by simp [hf]
          have hr : r ∈ reads := (List.mem_filter.1 hm').1
          simp only [nodeContent, ← hs, hf]
          have hc : ∀ x ∈ r.operands, contentIn memo x = contentIn memo' x := fun x hx =>
            hm x (List.mem_flatMap.2 ⟨r, hr, hx⟩)
          have hty : ∀ x ∈ r.operands, tyOf x = tyOf' x := fun x hx => ht x (List.mem_flatMap.2 ⟨r, hr, hx⟩)
          unfold RefRead.content
          cases hsrc : r.source with
          | none =>
            apply readContent_congr
            · intro x hx
              exact hc x (by rcases List.mem_cons.1 hx with h | h <;> simp [RefRead.operands, h])
            · exact hty r.version (by simp [RefRead.operands])
          | some src =>
            exact rangeRead_congr v src r.version r.path r.target.path (hc _ (by simp [RefRead.operands]))
              (fun x hx => hc x (by simp [RefRead.operands, hsrc, hx]))
              (fun x hx => hc x (by simp [RefRead.operands, hx]))
              (hty _ (by simp [RefRead.operands, hsrc, RangeSource.operands]))
              (hty _ (by simp [RefRead.operands]))
    | slot ver src path =>
      simp only [SNode.reads, List.mem_cons, List.mem_append] at hm ht
      exact rangeRead_congr v src ver path [] (hm ver (Or.inl rfl))
        (fun x hx => hm x (by
          rcases List.mem_cons.1 hx with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))))
        (fun x hx => hm x (Or.inr (Or.inr (Or.inr hx)))) (ht src.ref (Or.inr (Or.inl rfl))) (ht ver (Or.inl rfl))
    | extent ref =>
      have hr := hm ref List.mem_cons_self
      simp only [nodeContent, hr]
    | projection ver src =>
      simp only [SNode.reads, List.mem_cons] at hm hv
      have h1 := hv ver (Or.inl rfl)
      have h2 := hm src.ref (Or.inr (Or.inl rfl))
      have hp := parent_congr (memo := memo) (memo' := memo') src.projection
        (fun x hx => hm x (Or.inr (Or.inr hx)))
      simp only [nodeContent, h1, h2, hp]
    | measure x m =>
      have hr : (⟨nm, .val (.measure x m), ty⟩ : SNode σ).reads = [x] := rfl
      rw [hr] at ht hv
      have h2 := ht x List.mem_cons_self
      have h3 := hv x List.mem_cons_self
      simp only [nodeContent, h2, h3]
    | ref ts =>
      obtain ⟨hs, _, hg⟩ := targets_congr (σ := σ) v ts nm hm ht
      simp only [nodeContent, ← hs]
      cases hf : ts.find? (RefTarget.selected v memo) with
      | none => rfl
      | some t => exact hg t (List.mem_of_find?_eq_some hf)
    | summary ts =>
      obtain ⟨hs, ha, hg⟩ := targets_congr (σ := σ) v ts nm hm ht
      simp only [nodeContent, ← hs, ← ha]
      cases hf : ts.find? (RefTarget.selected v memo) with
      | none => rfl
      | some t =>
        dsimp only
        rw [hg t (List.mem_of_find?_eq_some hf)]
    | handed call =>
      have h := tableGives_congr (v := v) (v' := v) call (fun x hx => hm x hx) (fun x hx => ht x hx)
        (fun _ _ => rfl) (fun _ _ => rfl)
      simp only [nodeContent, h]
  | ver vr =>
    cases vr with
    | base => rfl
    | value x =>
      have hr : (⟨nm, .ver (.value x), ty⟩ : SNode σ).reads = [x] := rfl
      rw [hr] at hm
      have h1 := hm x List.mem_cons_self
      simp only [nodeContent, h1]
    | write old place wk =>
      have hw : (∀ x ∈ place.subscripts, contentIndex memo x = contentIndex memo' x) →
          ∀ w ty, walkPath σ (contentIndex memo) w ty place = walkPath σ (contentIndex memo') w ty place :=
        fun h w ty => walkPath_congr w ty place h
      cases wk with
      | value x =>
        have hr : (⟨nm, .ver (.write old place (.value x)), ty⟩ : SNode σ).reads =
            old :: (place.subscripts ++ [x]) := rfl
        rw [hr] at hm ht hv hi
        have h1 := hm x (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        have h2 := ht old List.mem_cons_self
        have h3 := hv old List.mem_cons_self
        have hw' := hw fun x hx => hi x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        simp only [nodeContent, h1, h2, h3, hw']
      | effect =>
        have hr : (⟨nm, .ver (.write old place .effect), ty⟩ : SNode σ).reads =
            old :: (place.subscripts ++ []) := rfl
        rw [hr] at ht hv hi
        have h2 := ht old List.mem_cons_self
        have h3 := hv old List.mem_cons_self
        have hw' := hw fun x hx => hi x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        simp only [nodeContent, h2, h3, hw']
      | consumed =>
        have hr : (⟨nm, .ver (.write old place .consumed), ty⟩ : SNode σ).reads =
            old :: (place.subscripts ++ []) := rfl
        rw [hr] at ht hv hi
        have h2 := ht old List.mem_cons_self
        have h3 := hv old List.mem_cons_self
        have hw' := hw fun x hx => hi x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        simp only [nodeContent, h2, h3, hw']
    | slots old src path wk =>
      simp only [SNode.reads, List.mem_cons, List.mem_append] at hm ht hv hi
      have h1 := hv old (Or.inl rfl)
      have h2 := hm src.ref (Or.inr (Or.inl rfl))
      have h3 := ht src.ref (Or.inr (Or.inl rfl))
      have h6 := ht old (Or.inl rfl)
      have hp := parent_congr (memo := memo) (memo' := memo') src.projection
        (fun x hx => hm x (Or.inr (Or.inr (Or.inl (Or.inl hx)))))
      have ha := fun b parent cap ty w => address_congr (σ := σ) src b parent cap ty w path
        (idx := contentIndex memo) (idx' := contentIndex memo')
        (fun x hx => hi x (Or.inr (Or.inr (Or.inl (Or.inr hx)))))
      cases wk with
      | value x =>
        have h4 := hv x (Or.inr (Or.inr (Or.inr List.mem_cons_self)))
        have h5 := hm x (Or.inr (Or.inr (Or.inr List.mem_cons_self)))
        simp only [nodeContent, h1, h2, h3, h4, h5, h6, hp, ha]
      | effect | consumed => simp only [nodeContent, h1, h2, h3, h6, hp, ha]
    | region old before src row =>
      simp only [SNode.reads, List.mem_cons, List.mem_append] at hm ht hv hi
      have h1 := hv old (Or.inl rfl)
      have h4 := hv before (Or.inr (Or.inl rfl))
      have h2 := hm src.ref (Or.inr (Or.inr (Or.inl rfl)))
      have h3 := ht src.ref (Or.inr (Or.inr (Or.inl rfl)))
      have h6 := ht before (Or.inr (Or.inl rfl))
      have hp := parent_congr (memo := memo) (memo' := memo') src.projection
        (fun x hx => hm x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      have ha : (row.positions.map fun x => (x, contentIndex memo x)) =
          (row.positions.map fun x => (x, contentIndex memo' x)) := by
        apply List.map_congr_left
        intro x hx
        rw [hi x (Or.inr (Or.inr (Or.inr (Or.inr hx))))]
      simp only [nodeContent, h1, h2, h3, h4, h6, hp, ha]
    | stored old call k t =>
      simp only [SNode.reads, List.mem_cons, List.mem_append] at hm ht hv
      have h1 := hm old (Or.inl rfl)
      have h2 := hv old (Or.inl rfl)
      have h := tablePuts_congr (v := v) (v' := v) call k t (fun x hx => hm x (Or.inr (Or.inl hx)))
        (fun x hx => ht x (Or.inr (Or.inl hx))) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun x hx => hm x (Or.inr (Or.inr hx))) rfl rfl
      have hl := tableLacks_congr (v := v) (v' := v) call k t (fun x hx => hm x (Or.inr (Or.inl hx)))
        (fun x hx => ht x (Or.inr (Or.inl hx))) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun x hx => hm x (Or.inr (Or.inr hx))) (fun x hx => ht x (Or.inr (Or.inr hx))) rfl rfl
      simp only [nodeContent, h1, h2, h, hl]
    | cond c choice chosen other =>
      have hr : (⟨nm, .ver (.cond c choice chosen other), ty⟩ : SNode σ).reads =
          chosen :: other :: choiceReads choice := rfl
      rw [hr] at hm
      have h1 := hm chosen List.mem_cons_self
      have h2 := hm other (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc := choiceHolds_congr (memo := memo) (memo' := memo') choice
        (fun x hx => hm x (by simp [hx]))
      simp only [nodeContent, h1, h2, hc]
    | joined j ins =>
      have hr : (⟨nm, .ver (.joined j ins), ty⟩ : SNode σ).reads = ins := rfl
      rw [hr] at hm
      cases hj : v.took j with
      | none => simp only [nodeContent, hj]
      | some i =>
        cases hx : ins[i]? with
        | none => simp only [nodeContent, hj, hx]
        | some x =>
          have h1 := hm x (mem_of_getElem? ins i x hx)
          simp only [nodeContent, hj, hx, h1]
    | header entering pats projected =>
      have hr : (⟨nm, .ver (.header entering pats projected), ty⟩ : SNode σ).reads = [entering] := rfl
      rw [hr] at ht hv hm
      have h1 := hm entering List.mem_cons_self
      have h2 := ht entering List.mem_cons_self
      have h3 := hv entering List.mem_cons_self
      simp only [nodeContent, h1, h2, h3]

/-- A node's content reads only the contents and the types of the nodes it
reads. -/
theorem evalNode_congr (v : SValuation) {memo memo' : List (String × Option Held)}
    {tyOf tyOf' : String → Option σ.Ty} (n : SNode σ)
    (hm : ∀ y ∈ n.reads, contentIn memo y = contentIn memo' y)
    (ht : ∀ y ∈ n.reads, tyOf y = tyOf' y) :
    evalNode σ v memo tyOf n = evalNode σ v memo' tyOf' n := by
  unfold evalNode
  rw [nodeContent_congr v n hm ht]

/-- The contents `evalAll` folds over a list of nodes. -/
def foldMemo (σ : StateSetting) (v : SValuation) (tyOf : String → Option σ.Ty) (ns : List (SNode σ)) :
    List (String × Option Held) :=
  ns.foldr (fun n memo => (n.name, evalNode σ v memo tyOf n) :: memo) []

theorem evalAll_eq (v : SValuation) (st : State σ) : evalAll σ v st = foldMemo σ v st.tyOf st.nodes := rfl

theorem foldMemo_cons (v : SValuation) (tyOf : String → Option σ.Ty) (n : SNode σ) (ns : List (SNode σ)) :
    foldMemo σ v tyOf (n :: ns) = (n.name, evalNode σ v (foldMemo σ v tyOf ns) tyOf n) :: foldMemo σ v tyOf ns :=
  rfl

/-- In a list of nodes with distinct names, each reading only older ones, a
node's content in the fold is its content over the whole fold. -/
theorem fold_content (v : SValuation) (tyOf : String → Option σ.Ty) :
    ∀ (ns : List (SNode σ)), noRepeat (ns.map (·.name)) = true → readsOlder ns = true →
      ∀ n ∈ ns, contentIn (foldMemo σ v tyOf ns) n.name = evalNode σ v (foldMemo σ v tyOf ns) tyOf n
  | [], _, _, n, hn => by cases hn
  | m :: rest, hnr, hro, n, hn => by
    obtain ⟨hm, hnr'⟩ := noRepeat_cons hnr
    obtain ⟨hreads, hro'⟩ := readsOlder_cons hro
    have ih := fold_content v tyOf rest hnr' hro'
    have hrest : ∀ y, (∃ k ∈ rest, k.name = y) →
        contentIn (foldMemo σ v tyOf (m :: rest)) y = contentIn (foldMemo σ v tyOf rest) y := by
      intro y hy
      obtain ⟨k, hk, he⟩ := hy
      rw [foldMemo_cons]
      apply contentIn_cons_ne
      rw [← he]
      exact ne_of_noRepeat hm hk
    rcases List.mem_cons.1 hn with he | hn'
    · rw [he]
      calc contentIn (foldMemo σ v tyOf (m :: rest)) m.name
          = evalNode σ v (foldMemo σ v tyOf rest) tyOf m := by rw [foldMemo_cons, contentIn_cons_self]
        _ = evalNode σ v (foldMemo σ v tyOf (m :: rest)) tyOf m :=
          evalNode_congr v m (fun y hy => (hrest y (hreads y hy)).symm) (fun _ _ => rfl)
    · calc contentIn (foldMemo σ v tyOf (m :: rest)) n.name
          = contentIn (foldMemo σ v tyOf rest) n.name := hrest n.name ⟨n, hn', rfl⟩
        _ = evalNode σ v (foldMemo σ v tyOf rest) tyOf n := ih n hn'
        _ = evalNode σ v (foldMemo σ v tyOf (m :: rest)) tyOf n :=
          evalNode_congr v n (fun y hy => (hrest y (readsOlder_mem rest hro' n hn' y hy)).symm)
            (fun _ _ => rfl)

/-- Two contents that each node of a list of nodes reading only older ones
takes as its own, over node types that agree, agree on the list's names. -/
theorem contents_agree (v : SValuation) (M M' : List (String × Option Held))
    (tyOf tyOf' : String → Option σ.Ty) :
    ∀ (ns : List (SNode σ)), readsOlder ns = true →
      (∀ n ∈ ns, contentIn M n.name = evalNode σ v M tyOf n) →
      (∀ n ∈ ns, contentIn M' n.name = evalNode σ v M' tyOf' n) →
      (∀ n ∈ ns, tyOf n.name = tyOf' n.name) →
      ∀ n ∈ ns, contentIn M' n.name = contentIn M n.name
  | [], _, _, _, _, n, hn => by cases hn
  | m :: rest, hro, hM, hM', ht, n, hn => by
    obtain ⟨hreads, hro'⟩ := readsOlder_cons hro
    have ih := contents_agree v M M' tyOf tyOf' rest hro'
      (fun k hk => hM k (List.mem_cons_of_mem _ hk)) (fun k hk => hM' k (List.mem_cons_of_mem _ hk))
      (fun k hk => ht k (List.mem_cons_of_mem _ hk))
    rcases List.mem_cons.1 hn with he | hn'
    · rw [he, hM' m List.mem_cons_self, hM m List.mem_cons_self]
      refine evalNode_congr v m (fun y hy => ?_) (fun y hy => ?_)
      · obtain ⟨k, hk, hke⟩ := hreads y hy
        rw [← hke]
        exact ih k hk
      · obtain ⟨k, hk, hke⟩ := hreads y hy
        rw [← hke]
        exact (ht k (List.mem_cons_of_mem _ hk)).symm
    · exact ih n hn'

/-- Among nodes with distinct names, a node is the one `find?` finds by its
name. -/
theorem find?_name_of_mem : ∀ (ns : List (SNode σ)), noRepeat (ns.map (·.name)) = true →
    ∀ n ∈ ns, ns.find? (·.name == n.name) = some n
  | [], _, n, hn => by cases hn
  | m :: rest, hnr, n, hn => by
    obtain ⟨hm, hnr'⟩ := noRepeat_cons hnr
    rcases List.mem_cons.1 hn with he | hn'
    · rw [he]
      simp
    · have hne : n.name ≠ m.name := ne_of_noRepeat hm hn'
      have hb : (m.name == n.name) = false := by simpa using hne.symm
      rw [List.find?_cons, hb]
      exact find?_name_of_mem rest hnr' n hn'

theorem node?_of_mem {st : State σ} (hnr : noRepeat (st.nodes.map (·.name)) = true) {n : SNode σ}
    (hn : n ∈ st.nodes) : st.node? n.name = some n :=
  find?_name_of_mem st.nodes hnr n hn

theorem tyOf_of_mem {st : State σ} (hnr : noRepeat (st.nodes.map (·.name)) = true) {n : SNode σ}
    (hn : n ∈ st.nodes) : st.tyOf n.name = some n.ty := by
  simp [State.tyOf, node?_of_mem hnr hn]

/-- Contents under a larger state: where two states are well formed and every
node of the first is a node of the second, each node of the first has the
same content in both under one valuation. It is over the nodes the states
share, in whatever order each lists them. -/
theorem content_sub (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) :
    ∀ n ∈ st.nodes, contentIn (evalAll σ v st') n.name = contentIn (evalAll σ v st) n.name := by
  obtain ⟨hnr, hro, _, _⟩ := wf_parts hw
  obtain ⟨hnr', hro', _, _⟩ := wf_parts hw'
  exact contents_agree v (evalAll σ v st) (evalAll σ v st') st.tyOf st'.tyOf st.nodes hro
    (fun k hk => fold_content v st.tyOf st.nodes hnr hro k hk)
    (fun k hk => fold_content v st'.tyOf st'.nodes hnr' hro' k (hsub k hk))
    (fun k hk => by rw [tyOf_of_mem hnr hk, tyOf_of_mem hnr' (hsub k hk)])

/-! ## The point frame -/

/-- A name with a content under a valuation is a node of the state. -/
theorem mem_evalFold (v : SValuation) (tyOf : String → Option σ.Ty) :
    ∀ (ns : List (SNode σ)) (p : String × Option Held),
      p ∈ ns.foldr (fun n memo => (n.name, evalNode σ v memo tyOf n) :: memo) [] → ∃ n ∈ ns, n.name = p.1
  | [], p, h => by simp at h
  | n :: ns, p, h => by
    rw [List.foldr_cons, List.mem_cons] at h
    rcases h with h | h
    · subst h
      exact ⟨n, List.mem_cons_self, rfl⟩
    · obtain ⟨m, hm, he⟩ := mem_evalFold v tyOf ns p h
      exact ⟨m, List.mem_cons_of_mem _ hm, he⟩

theorem node_of_content {v : SValuation} {st : State σ} {x : String} {h : Held}
    (hc : contentIn (evalAll σ v st) x = some h) : ∃ n ∈ st.nodes, n.name = x := by
  unfold contentIn at hc
  cases hl : (evalAll σ v st).lookup x with
  | none => rw [hl] at hc; simp at hc
  | some o =>
    obtain ⟨n, hn, he⟩ := mem_evalFold v st.tyOf st.nodes (x, o) (mem_of_lookup _ hl)
    exact ⟨n, hn, he⟩

/-- A node's name has a type. -/
theorem tyOf_of_node {st : State σ} {x : String} (h : ∃ n ∈ st.nodes, n.name = x) :
    ∃ ty, st.tyOf x = some ty := by
  obtain ⟨n, hn, he⟩ := h
  unfold State.tyOf State.node?
  cases hf : st.nodes.find? (·.name == x) with
  | none =>
    have hno := List.find?_eq_none.1 hf n hn
    simp [he] at hno
  | some m => exact ⟨m.ty, rfl⟩

theorem pointEntry_spec {st : State σ} {v : SValuation} {x : String} {e : RootEntry σ.toRelSetting}
    (h : pointEntry σ st v x = some e) :
    e.name = x ∧ ∃ r ver p, st.names.lookup x = some r ∧ st.roots.lookup r = some ver ∧ v.place r = some p ∧
      e.root = p.root ∧ contentIn (evalAll σ v st) ver = some e.held ∧ st.tyOf ver = some e.ty := by
  cases hl : st.names.lookup x with
  | none => simp [pointEntry, hl] at h
  | some r =>
    cases hv : st.rootVer r with
    | none => simp [pointEntry, hl, hv] at h
    | some ver =>
      cases hp : v.place r with
      | none => simp [pointEntry, hl, hv, hp] at h
      | some p =>
        cases hc : contentIn (evalAll σ v st) ver with
        | none => simp [pointEntry, hl, hv, hp, hc] at h
        | some hd =>
          cases ht : st.tyOf ver with
          | none => simp [pointEntry, hl, hv, hp, hc, ht] at h
          | some ty =>
            have h' : some ({ name := x, root := p.root, held := hd, ty } : RootEntry σ.toRelSetting)
                = some e := by
              rw [← h]
              simp [pointEntry, hl, hv, hp, hc, ht]
            cases h'
            -- Each `cases` with an equation above put its value into the goal.
            refine ⟨rfl, r, ver, p, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | assumption

theorem formal?_of_name {st : State σ} {x r : String} (hl : st.names.lookup x = some r) :
    st.formal? r = none := by
  have h : st.names.any (·.2 == r) = true :=
    List.any_eq_true.mpr ⟨(x, r), mem_of_lookup _ hl, by simp⟩
  simp [State.formal?, h]

/-- A state describes the point frame of an arrival it covers, under the
valuation that covers it: the frame's roots hold its versions' contents,
values of their types, which the arrival's store holds at their places. -/
theorem coversUnder_models {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hc : CoversUnder σ st a v) : ModelsUnder σ st (pointFrame σ st v a) v := by
  obtain ⟨_, hplace, hch, hroots, hfacts⟩ := hc
  unfold ModelsUnder
  refine ⟨hch, rfl, ?_, ?_, ?_, ?_, hfacts⟩
  · intro e he
    have he' : e ∈ st.names.filterMap (fun p => pointEntry σ st v p.1) := he
    obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 he'
    obtain ⟨hn, r, ver, _, hl, hr, _, _, hco, ht⟩ := pointEntry_spec hq
    exact ⟨r, ver, by rw [hn]; exact hl, hr, hco, ht⟩
  · intro e he
    have he' : e ∈ st.names.filterMap (fun p => pointEntry σ st v p.1) := he
    obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 he'
    obtain ⟨_, r, ver, _, hl, hr, _, _, hco, ht⟩ := pointEntry_spec hq
    obtain ⟨_, _, hroot⟩ := hroots (r, ver) (mem_of_lookup _ hr)
    simp only [RootAgreement, formal?_of_name hl] at hroot
    obtain ⟨hstore, hty, _⟩ := hroot
    exact hty e.held e.ty (hstore.trans hco) ht
  · intro x r ver h hl hr hco
    obtain ⟨ty, ht⟩ := tyOf_of_node (node_of_content hco)
    obtain ⟨p, hpa, _⟩ := hroots (r, ver) (mem_of_lookup _ hr)
    have hv : st.rootVer r = some ver := hr
    have hp : v.place r = some p := by rw [hplace]; exact hpa
    have hpe : pointEntry σ st v x = some { name := x, root := p.root, held := h, ty } := by
      simp [pointEntry, hl, hv, hp, hco, ht]
    refine ⟨{ name := x, root := p.root, held := h, ty }, ?_, rfl⟩
    show _ ∈ st.names.filterMap (fun p => pointEntry σ st v p.1)
    exact List.mem_filterMap.2 ⟨(x, r), mem_of_lookup _ hl, hpe⟩
  · intro r hr p hp
    obtain ⟨p', hp', hroot⟩ := hroots r hr
    rw [hplace] at hp
    rw [hp] at hp'
    cases hp'
    exact hroot

/-- A state that covers an arrival describes a frame. -/
theorem covers_models {st : State σ} {a : ArrivalAt σ} (h : Covers σ st a) :
    ∃ f, Models σ st f := by
  obtain ⟨v, hv⟩ := h
  exact ⟨pointFrame σ st v a, v, coversUnder_models hv⟩

/-! ## Frames that agree on the roots of the names a clause reads

Part L7's `Frames` lemmas compare frames that differ in their bound
variables; these compare a frame with the same frame over other roots, where
the two agree at each name a clause reads that no bound variable hides. -/

section Roots

variable {τ : RelSetting}

/-- A frame's root of a name is the one another list of roots gives it,
unless a bound variable of the frame hides the name. -/
def RootsAgree (f : RelFrame τ) (rs : List (RootEntry τ)) (y : String) : Prop :=
  List.lookup y f.bound = none → f.lookup y = ({ f with roots := rs } : RelFrame τ).lookup y

theorem tyOf_roots (f : RelFrame τ) (rs : List (RootEntry τ)) (x : String) (hx : RootsAgree f rs x) :
    f.tyOf x = ({ f with roots := rs } : RelFrame τ).tyOf x := by
  cases hb : List.lookup x f.bound with
  | some z => simp only [RelFrame.tyOf, hb]
  | none => simp only [RelFrame.tyOf, hb, hx hb]

theorem readAt_name_roots (f : RelFrame τ) (rs : List (RootEntry τ)) (x : String) (a : Bool)
    (hx : RootsAgree f rs x) :
    readAt τ f a (.name x) = readAt τ { f with roots := rs } a (.name x) := by
  cases hb : List.lookup x f.bound with
  | some z => simp only [readAt, hb]
  | none => simp only [readAt, hb, hx hb] <;> rfl

mutual
/-- Two frames that differ only in their roots, and agree at the names a term
holds, give it one type. -/
theorem typeOf_roots (f : RelFrame τ) (rs : List (RootEntry τ)) :
    ∀ (t : Term), (∀ y ∈ Frames.occ t, RootsAgree f rs y) →
      typeOf τ f.tyOf t = typeOf τ ({ f with roots := rs } : RelFrame τ).tyOf t
  | .lit .., _ => by simp only [typeOf]
  | .flt .., _ => by simp only [typeOf]
  | .name x, h => by
    simp only [typeOf]
    exact tyOf_roots f rs x (h x (by simp [Frames.occ]))
  | .entry t, h => by simp only [typeOf, typeOf_roots f rs t h]
  | .field t _, h => by simp only [typeOf, typeOf_roots f rs t h]
  | .payload t _ _, h => by simp only [typeOf, typeOf_roots f rs t h]
  | .deref t, h => by simp only [typeOf, typeOf_roots f rs t h]
  | .index t _, h => by
    simp only [typeOf, typeOf_roots f rs t fun y hy => h y (by simp [Frames.occ, hy])]
  | .measure t _, h => by simp only [typeOf, typeOf_roots f rs t h]
  | .row _ _ args, h => by simp only [typeOf, typesOf_roots f rs args h]
  | .add x _, h => by
    simp only [typeOf, typeOf_roots f rs x fun y hy => h y (by simp [Frames.occ, hy])]
  | .sub x _, h => by
    simp only [typeOf, typeOf_roots f rs x fun y hy => h y (by simp [Frames.occ, hy])]
  | .mul x _, h => by
    simp only [typeOf, typeOf_roots f rs x fun y hy => h y (by simp [Frames.occ, hy])]

/-- The same, for operands' types. -/
theorem typesOf_roots (f : RelFrame τ) (rs : List (RootEntry τ)) :
    ∀ (ts : Terms), (∀ y ∈ Frames.occs ts, RootsAgree f rs y) →
      typesOf τ f.tyOf ts = typesOf τ ({ f with roots := rs } : RelFrame τ).tyOf ts
  | .nil, _ => by simp only [typesOf]
  | .cons t r, h => by
    simp only [typesOf, typeOf_roots f rs t fun y hy => h y (by simp [Frames.occs, hy]),
      typesOf_roots f rs r fun y hy => h y (by simp [Frames.occs, hy])]
end

mutual
/-- Two frames that differ only in their roots, and agree at the names a term
holds, give it one read. -/
theorem readAt_roots (f : RelFrame τ) (rs : List (RootEntry τ)) :
    ∀ (t : Term) (a : Bool), (∀ y ∈ Frames.occ t, RootsAgree f rs y) →
      readAt τ f a t = readAt τ { f with roots := rs } a t
  | .name x, a, h => readAt_name_roots f rs x a (h x (by simp [Frames.occ]))
  | .entry t, _, h => by
    rw [rel_readAt_entry, rel_readAt_entry, readAt_roots f rs t true h]
  | .field t fl, a, h => by
    rw [rel_readAt_field, rel_readAt_field, readAt_roots f rs t a h]
  | .payload t v fl, a, h => by
    rw [rel_readAt_payload, rel_readAt_payload, readAt_roots f rs t a h]
  | .deref t, a, h => by
    rw [rel_readAt_deref, rel_readAt_deref, readAt_roots f rs t a h] <;> rfl
  | .index t i, a, h => by
    have ht : ∀ y ∈ Frames.occ t, RootsAgree f rs y := fun y hy => h y (by simp [Frames.occ, hy])
    have hi : ∀ y ∈ Frames.occ i, RootsAgree f rs y := fun y hy => h y (by simp [Frames.occ, hy])
    exact Frames.readAt_index_agree (evalVal_roots f rs i hi) (readAt_roots f rs t a ht)
  | .lit .., _, _ => by simp only [rel_readAt_lit]
  | .flt .., _, _ => by simp only [rel_readAt_flt]
  | .measure .., _, _ => by simp only [rel_readAt_measure]
  | .row .., _, _ => by simp only [rel_readAt_row]
  | .add .., _, _ => by simp only [rel_readAt_add]
  | .sub .., _, _ => by simp only [rel_readAt_sub]
  | .mul .., _, _ => by simp only [rel_readAt_mul]

/-- The same, for a term's value. -/
theorem evalVal_roots (f : RelFrame τ) (rs : List (RootEntry τ)) :
    ∀ (t : Term), (∀ y ∈ Frames.occ t, RootsAgree f rs y) →
      evalVal τ f t = evalVal τ { f with roots := rs } t
  | .lit .., _ => rfl
  | .flt .., _ => rfl
  | .name x, h => by
    have hx := h x (by simp [Frames.occ])
    cases hb : List.lookup x f.bound with
    | some z => simp only [evalVal, hb]
    | none => simp only [evalVal, hb, hx hb] <;> rfl
  | .entry t, h => evalVal_entry_roots f rs t h
  | .field t fl, h => by
    rw [rel_evalVal_field, rel_evalVal_field, rel_readAt_field, rel_readAt_field,
      readAt_roots f rs t false h]
  | .payload t v fl, h => by
    rw [rel_evalVal_payload, rel_evalVal_payload, rel_readAt_payload, rel_readAt_payload,
      readAt_roots f rs t false h]
  | .deref t, h => by
    rw [rel_evalVal_deref, rel_evalVal_deref, rel_readAt_deref, rel_readAt_deref,
      readAt_roots f rs t false h] <;> rfl
  | .index t i, h => by
    have ht : ∀ y ∈ Frames.occ t, RootsAgree f rs y := fun y hy => h y (by simp [Frames.occ, hy])
    have hi : ∀ y ∈ Frames.occ i, RootsAgree f rs y := fun y hy => h y (by simp [Frames.occ, hy])
    rw [rel_evalVal_index, rel_evalVal_index,
      Frames.readAt_index_agree (evalVal_roots f rs i hi) (readAt_roots f rs t false ht)]
  | .measure t m, h => by
    rw [rel_evalVal_measure, rel_evalVal_measure, readAt_roots f rs t false h]
  | .row r tys args, h => by
    have hv := evalVals_roots f rs args h
    have ht := typesOf_roots f rs args h
    simp only [evalVal, hv, ht]
  | .add x y, h => by
    have hx := evalVal_roots f rs x fun z hz => h z (by simp [Frames.occ, hz])
    have hy := evalVal_roots f rs y fun z hz => h z (by simp [Frames.occ, hz])
    simp only [evalVal, hx, hy]
  | .sub x y, h => by
    have hx := evalVal_roots f rs x fun z hz => h z (by simp [Frames.occ, hz])
    have hy := evalVal_roots f rs y fun z hz => h z (by simp [Frames.occ, hz])
    simp only [evalVal, hx, hy]
  | .mul x y, h => by
    have hx := evalVal_roots f rs x fun z hz => h z (by simp [Frames.occ, hz])
    have hy := evalVal_roots f rs y fun z hz => h z (by simp [Frames.occ, hz])
    simp only [evalVal, hx, hy]

/-- The same, for a value under the entry former. -/
theorem evalVal_entry_roots (f : RelFrame τ) (rs : List (RootEntry τ)) :
    ∀ (t : Term), (∀ y ∈ Frames.occ t, RootsAgree f rs y) →
      evalVal τ f (.entry t) = evalVal τ { f with roots := rs } (.entry t)
  | .entry t, h => by
    rw [rel_evalVal_entry_entry, rel_evalVal_entry_entry]
    exact evalVal_entry_roots f rs t h
  | .measure t m, h => by
    rw [rel_evalVal_entry_measure, rel_evalVal_entry_measure, readAt_roots f rs t true h]
  | .name x, h => by
    rw [Frames.evalVal_entry_name, Frames.evalVal_entry_name,
      readAt_name_roots f rs x true (h x (by simp [Frames.occ]))]
  | .field t fl, h => by
    rw [rel_evalVal_entry_field, rel_evalVal_entry_field, rel_readAt_field, rel_readAt_field,
      readAt_roots f rs t true h]
  | .payload t v fl, h => by
    rw [rel_evalVal_entry_payload, rel_evalVal_entry_payload, rel_readAt_payload,
      rel_readAt_payload, readAt_roots f rs t true h]
  | .deref t, h => by
    rw [rel_evalVal_entry_deref, rel_evalVal_entry_deref, rel_readAt_deref, rel_readAt_deref,
      readAt_roots f rs t true h] <;> rfl
  | .index t i, h => by
    have ht : ∀ y ∈ Frames.occ t, RootsAgree f rs y := fun y hy => h y (by simp [Frames.occ, hy])
    have hi : ∀ y ∈ Frames.occ i, RootsAgree f rs y := fun y hy => h y (by simp [Frames.occ, hy])
    rw [rel_evalVal_entry_index, rel_evalVal_entry_index,
      Frames.readAt_index_agree (evalVal_roots f rs i hi) (readAt_roots f rs t true ht)]
  | .lit .., _ => by simp only [rel_evalVal_entry_lit]
  | .flt .., _ => by simp only [rel_evalVal_entry_flt]
  | .row .., _ => by simp only [rel_evalVal_entry_row]
  | .add .., _ => by simp only [rel_evalVal_entry_add]
  | .sub .., _ => by simp only [rel_evalVal_entry_sub]
  | .mul .., _ => by simp only [rel_evalVal_entry_mul]

/-- The same, for operands. -/
theorem evalVals_roots (f : RelFrame τ) (rs : List (RootEntry τ)) :
    ∀ (ts : Terms), (∀ y ∈ Frames.occs ts, RootsAgree f rs y) →
      evalVals τ f ts = evalVals τ { f with roots := rs } ts
  | .nil, _ => rfl
  | .cons t rest, h => by
    have ht := evalVal_roots f rs t fun z hz => h z (by simp [Frames.occs, hz])
    have hr := evalVals_roots f rs rest fun z hz => h z (by simp [Frames.occs, hz])
    simp only [evalVals, ht, hr]
end

/-- The same, for a relation's truth value. -/
theorem evalRel_roots (f : RelFrame τ) (rs : List (RootEntry τ)) :
    ∀ (r : Rel), (∀ y ∈ RelSubst.relNames r, RootsAgree f rs y) →
      evalRel τ f r = evalRel τ { f with roots := rs } r
  | .truth1 k a, h => by
    have ih := evalRel_roots f rs a h
    cases k with
    | bnot => simp only [evalRel, ih]
    | _ => rfl
  | .truth2 k a b, h => by
    have iha := evalRel_roots f rs a fun y hy => h y (by simp [RelSubst.relNames, hy])
    have ihb := evalRel_roots f rs b fun y hy => h y (by simp [RelSubst.relNames, hy])
    cases k with
    | bnot => rfl
    | _ => simp only [evalRel, iha, ihb]
  | .paired a b, h => by
    have ha := evalVal_roots f rs a fun y hy => h y (by simp [RelSubst.relNames, hy])
    have hb := evalVal_roots f rs b fun y hy => h y (by simp [RelSubst.relNames, hy])
    simp only [evalRel, ha, hb]
  | .cmp op a b, h => by
    have ha := evalVal_roots f rs a fun y hy => h y (by simp [RelSubst.relNames, hy])
    have hb := evalVal_roots f rs b fun y hy => h y (by simp [RelSubst.relNames, hy])
    simp only [evalRel, ha, hb]
  | .defined q a b, h => by
    have ha : ∀ y ∈ Frames.occ a, RootsAgree f rs y := fun y hy => h y (by simp [RelSubst.relNames, hy])
    have hb : ∀ y ∈ Frames.occ b, RootsAgree f rs y := fun y hy => h y (by simp [RelSubst.relNames, hy])
    have hab : ∀ y ∈ Frames.occs (.cons a (.cons b .nil)), RootsAgree f rs y := by
      intro y hy
      simp only [Frames.occs, List.mem_append] at hy
      rcases hy with hy | hy | hy
      · exact ha y hy
      · exact hb y hy
      · simp at hy
    have hta := typeOf_roots f rs a ha
    have hts := typesOf_roots f rs _ hab
    have hvs := evalVals_roots f rs _ hab
    simp only [evalRel, evalQuery, hta, hts, hvs]
  | .isV t neg v, h => by
    simp only [evalRel]
    rw [variantOperand_congr rfl (typeOf_roots f rs t h) (evalVal_roots f rs t h) (readAt_roots f rs t false h)]
  | .unchanged t, h => by
    have h1 := readAt_roots f rs t false h
    have h2 := readAt_roots f rs t true h
    have h3 := evalVal_roots f rs t h
    have h4 := evalVal_roots f rs (.entry t) h
    simp only [evalRel, evalInt, h1, h2, h3, h4]
  | .bare t, h => by
    cases t with
    | row q tys args =>
      have hs := evalVals_roots f rs args h
      have ht := typesOf_roots f rs args h
      simp only [evalRel, evalQuery, hs, ht]
    | _ => rfl

mutual
/-- A name a term in formation's form holds is one the term holds. -/
theorem occ_normAt : ∀ (t : Term) (e : Bool) (y : String), y ∈ Frames.occ (t.normAt e) → y ∈ Frames.occ t
  | .lit .., _, _, h => by simp [Term.normAt, Frames.occ] at h
  | .flt .., _, _, h => by simp [Term.normAt, Frames.occ] at h
  | .name x, e, y, h => by
    cases e <;> simpa [Term.normAt, Frames.occ] using h
  | .entry t, _, y, h => occ_normAt t true y h
  | .field t _, e, y, h => occ_normAt t e y h
  | .payload t _ _, e, y, h => occ_normAt t e y h
  | .deref t, e, y, h => occ_normAt t e y h
  | .index t i, e, y, h => by
    simp only [Term.normAt, Frames.occ, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (occ_normAt t e y h)
    · exact Or.inr (occ_normAt i false y h)
  | .measure t _, e, y, h => occ_normAt t e y h
  | .row _ _ args, _, y, h => occs_normAt args y h
  | .add a b, e, y, h => by
    simp only [Term.normAt, Frames.occ, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (occ_normAt a e y h)
    · exact Or.inr (occ_normAt b e y h)
  | .sub a b, e, y, h => by
    simp only [Term.normAt, Frames.occ, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (occ_normAt a e y h)
    · exact Or.inr (occ_normAt b e y h)
  | .mul a b, e, y, h => by
    simp only [Term.normAt, Frames.occ, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (occ_normAt a e y h)
    · exact Or.inr (occ_normAt b e y h)

theorem occs_normAt : ∀ (ts : Terms) (y : String), y ∈ Frames.occs (Terms.normAt ts) → y ∈ Frames.occs ts
  | .nil, _, h => h
  | .cons t r, y, h => by
    simp only [Terms.normAt, Frames.occs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (occ_normAt t false y h)
    · exact Or.inr (occs_normAt r y h)
end

mutual
/-- A name a read a term forms holds is one the term holds. -/
theorem occ_formedReads : ∀ (t s : Term), s ∈ t.formedReads → ∀ y ∈ Frames.occ s, y ∈ Frames.occ t
  | .lit .., s, hs, _, _ => by simp [Term.formedReads] at hs
  | .flt .., s, hs, _, _ => by simp [Term.formedReads] at hs
  | .name x, s, hs, y, hy => by
    have hsx : s = .name x := by simpa [Term.formedReads] using hs
    rw [hsx] at hy
    exact hy
  | .entry t, s, hs, y, hy => by
    have hsx : s = .entry t := by simpa [Term.formedReads] using hs
    rw [hsx] at hy
    exact hy
  | .field t fl, s, hs, y, hy => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact occ_formedReads t s hs y hy
    · rw [hs] at hy
      exact hy
  | .payload t v fl, s, hs, y, hy => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact occ_formedReads t s hs y hy
    · rw [hs] at hy
      exact hy
  | .deref t, s, hs, y, hy => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact occ_formedReads t s hs y hy
    · rw [hs] at hy
      exact hy
  | .index t i, s, hs, y, hy => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | hs
    · exact List.mem_append_left _ (occ_formedReads t s hs y hy)
    · exact List.mem_append_right _ (occ_formedReads i s hs y hy)
    · rw [hs] at hy
      exact hy
  | .measure t m, s, hs, y, hy => by
    simp only [Term.formedReads, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | hs
    · exact occ_formedReads t s hs y hy
    · rw [hs] at hy
      exact hy
  | .row _ _ args, s, hs, y, hy => occs_formedReads args s hs y hy
  | .add a b, s, hs, y, hy => by
    simp only [Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · exact List.mem_append_left _ (occ_formedReads a s hs y hy)
    · exact List.mem_append_right _ (occ_formedReads b s hs y hy)
  | .sub a b, s, hs, y, hy => by
    simp only [Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · exact List.mem_append_left _ (occ_formedReads a s hs y hy)
    · exact List.mem_append_right _ (occ_formedReads b s hs y hy)
  | .mul a b, s, hs, y, hy => by
    simp only [Term.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · exact List.mem_append_left _ (occ_formedReads a s hs y hy)
    · exact List.mem_append_right _ (occ_formedReads b s hs y hy)

theorem occs_formedReads : ∀ (ts : Terms) (s : Term), s ∈ Terms.formedReads ts →
    ∀ y ∈ Frames.occ s, y ∈ Frames.occs ts
  | .nil, s, hs, _, _ => by simp [Terms.formedReads] at hs
  | .cons t r, s, hs, y, hy => by
    simp only [Terms.formedReads, List.mem_append] at hs
    rcases hs with hs | hs
    · exact List.mem_append_left _ (occ_formedReads t s hs y hy)
    · exact List.mem_append_right _ (occs_formedReads r s hs y hy)
end

/-- A name a read of a relation holds is one the relation holds. -/
theorem rel_reads_occ : ∀ (r : Rel) (s : Term), s ∈ r.reads → ∀ y ∈ Frames.occ s, y ∈ RelSubst.relNames r
  | .truth1 _ a, s, hs, y, hy => rel_reads_occ a s hs y hy
  | .truth2 _ a b, s, hs, y, hy => by
    simp only [Rel.reads, List.mem_append] at hs
    simp only [RelSubst.relNames, List.mem_append]
    rcases hs with hs | hs
    · exact Or.inl (rel_reads_occ a s hs y hy)
    · exact Or.inr (rel_reads_occ b s hs y hy)
  | .paired a b, s, hs, y, hy => by
    simp only [Rel.reads, Term.reads, Term.norm, List.mem_append] at hs
    simp only [RelSubst.relNames, List.mem_append]
    rcases hs with hs | hs
    · exact Or.inl (occ_normAt a false y (occ_formedReads _ s hs y hy))
    · exact Or.inr (occ_normAt b false y (occ_formedReads _ s hs y hy))
  | .cmp _ a b, s, hs, y, hy => by
    simp only [Rel.reads, Term.reads, Term.norm, List.mem_append] at hs
    simp only [RelSubst.relNames, List.mem_append]
    rcases hs with hs | hs
    · exact Or.inl (occ_normAt a false y (occ_formedReads _ s hs y hy))
    · exact Or.inr (occ_normAt b false y (occ_formedReads _ s hs y hy))
  | .defined _ a b, s, hs, y, hy => by
    simp only [Rel.reads, Term.reads, Term.norm, List.mem_append] at hs
    simp only [RelSubst.relNames, List.mem_append]
    rcases hs with hs | hs
    · exact Or.inl (occ_normAt a false y (occ_formedReads _ s hs y hy))
    · exact Or.inr (occ_normAt b false y (occ_formedReads _ s hs y hy))
  | .isV t _ _, s, hs, y, hy => by
    simp only [Rel.reads, Term.reads, Term.norm] at hs
    exact occ_normAt t false y (occ_formedReads _ s hs y hy)
  | .unchanged t, s, hs, y, hy => by
    simp only [Rel.reads, Term.reads, Term.norm, List.mem_append] at hs
    rcases hs with hs | hs
    · exact occ_normAt t false y (occ_formedReads _ s hs y hy)
    · exact occ_normAt (.entry t) false y (occ_formedReads _ s hs y hy)
  | .bare t, s, hs, y, hy => by
    simp only [Rel.reads, Term.reads, Term.norm] at hs
    exact occ_normAt t false y (occ_formedReads _ s hs y hy)

theorem definedIn_roots (f : RelFrame τ) (rs : List (RootEntry τ)) (t : Term)
    (h : ∀ y ∈ Frames.occ t, RootsAgree f rs y) :
    t.definedIn τ f = t.definedIn τ { f with roots := rs } := by
  unfold Term.definedIn
  rw [evalVal_roots f rs t h, readAt_roots f rs t false h]

theorem concludes_roots (f : RelFrame τ) (rs : List (RootEntry τ)) (gs : List Rel) (r : Rel)
    (hg : ∀ g ∈ gs, ∀ y ∈ RelSubst.relNames g, RootsAgree f rs y)
    (hr : ∀ y ∈ RelSubst.relNames r, RootsAgree f rs y) :
    concludes τ f gs r ↔ concludes τ { f with roots := rs } gs r := by
  have hdef : ∀ t ∈ gs.flatMap Rel.reads ++ r.reads,
      t.definedIn τ f = t.definedIn τ { f with roots := rs } := by
    intro t ht
    apply definedIn_roots
    intro y hy
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨g, hgm, htg⟩ := List.mem_flatMap.1 ht
      exact hg g hgm y (rel_reads_occ g t htg y hy)
    · exact hr y (rel_reads_occ r t ht y hy)
  have hgs : ∀ g ∈ gs, evalRel τ f g = evalRel τ { f with roots := rs } g :=
    fun g hgm => evalRel_roots f rs g (hg g hgm)
  have hrr := evalRel_roots f rs r hr
  unfold concludes
  constructor
  · intro H hd hgt
    rw [← hrr]
    exact H (fun t ht => (hdef t ht).trans (hd t ht)) (fun g hgm => (hgs g hgm).trans (hgt g hgm))
  · intro H hd hgt
    rw [hrr]
    exact H (fun t ht => (hdef t ht).symm.trans (hd t ht)) (fun g hgm => (hgs g hgm).symm.trans (hgt g hgm))

/-- The roots of a range clause's reads agree: at each binder, those its
range reads, with the binders before it bound; then those its guards and
conclusions read, with every binder bound. -/
def ScopedAgree (rs : List (RootEntry τ)) (c : RangeClause) : RelFrame τ → List Binder → Prop
  | f, [] => ∀ r ∈ c.guards ++ c.concl, ∀ y ∈ RelSubst.relNames r, RootsAgree f rs y
  | f, b :: bs => (∀ y ∈ Frames.occ b.lo ++ Frames.occ b.hi, RootsAgree f rs y) ∧
      ∀ z, ScopedAgree rs c (f.bind b.var z) bs

theorem holdsFrom_roots (rs : List (RootEntry τ)) (c : RangeClause) :
    ∀ (bs : List Binder) (f : RelFrame τ), ScopedAgree rs c f bs →
      (holdsFrom τ c f bs ↔ holdsFrom τ c { f with roots := rs } bs)
  | [], f, h => by
    have hg : ∀ g ∈ c.guards, ∀ y ∈ RelSubst.relNames g, RootsAgree f rs y :=
      fun g hgm => h g (List.mem_append_left _ hgm)
    simp only [holdsFrom]
    constructor
    · intro H r hr
      exact (concludes_roots f rs c.guards r hg (h r (List.mem_append_right _ hr))).1 (H r hr)
    · intro H r hr
      exact (concludes_roots f rs c.guards r hg (h r (List.mem_append_right _ hr))).2 (H r hr)
  | b :: bs, f, h => by
    obtain ⟨hb, hrest⟩ := h
    have hlo := evalVal_roots f rs b.lo fun y hy => hb y (List.mem_append_left _ hy)
    have hhi := evalVal_roots f rs b.hi fun y hy => hb y (List.mem_append_right _ hy)
    have ih : ∀ z, holdsFrom τ c (f.bind b.var z) bs ↔
        holdsFrom τ c (({ f with roots := rs } : RelFrame τ).bind b.var z) bs :=
      fun z => holdsFrom_roots rs c bs (f.bind b.var z) (hrest z)
    simp only [holdsFrom, evalInt, hlo, hhi]
    constructor
    · rintro ⟨lo, hi, h1, h2, h3⟩
      exact ⟨lo, hi, h1, h2, fun z hz1 hz2 => (ih z).1 (h3 z hz1 hz2)⟩
    · rintro ⟨lo, hi, h1, h2, h3⟩
      exact ⟨lo, hi, h1, h2, fun z hz1 hz2 => (ih z).2 (h3 z hz1 hz2)⟩

/-- The roots a clause reads agree: a relation's at each name it holds, a
range clause's as `ScopedAgree` says. -/
def StatedAgree (rs : List (RootEntry τ)) (f : RelFrame τ) : Stated → Prop
  | .rel r => ∀ y ∈ RelSubst.relNames r, RootsAgree f rs y
  | .range c => ScopedAgree rs c f c.binders

/-- Frames that agree on the roots of the names a clause reads give it one
truth value. -/
theorem holds_roots (f : RelFrame τ) (rs : List (RootEntry τ)) :
    ∀ (s : Stated), StatedAgree rs f s → (Holds τ f s ↔ Holds τ { f with roots := rs } s)
  | .rel r, h => Iff.of_eq (congrArg (· = some true) (evalRel_roots f rs r h))
  | .range c, h => holdsFrom_roots rs c c.binders f h

theorem rootsAgree_of_bound {f : RelFrame τ} {rs : List (RootEntry τ)} {y : String}
    (h : (List.lookup y f.bound).isSome = true) : RootsAgree f rs y := by
  intro hn
  rw [hn] at h
  simp at h

theorem lookup_bind_isSome {f : RelFrame τ} {x y : String} {z : Int}
    (h : y = x ∨ (List.lookup y f.bound).isSome = true) : (List.lookup y (f.bind x z).bound).isSome = true := by
  show (List.lookup y ((x, z) :: f.bound)).isSome = true
  rw [List.lookup_cons]
  cases hb : y == x
  · rcases h with h | h
    · rw [beq_iff_eq.2 h] at hb
      cases hb
    · exact h
  · rfl

/-- The roots of a range clause's reads agree, at each binder and then at its
guards and conclusions, where each binder's range reads only the bound
variables of the binders before it, and the frames agree at every other name
the clause reads. -/
theorem scopedAgree_of (rs : List (RootEntry τ)) (c : RangeClause) (N : List String)
    (hgc : ∀ r ∈ c.guards ++ c.concl, ∀ y ∈ RelSubst.relNames r, y ∈ N ∨ y ∈ c.binders.map (·.var)) :
    ∀ (bs : List Binder) (bound : List String) (f : RelFrame τ),
      scopedFrom (c.binders.map (·.var)) bound bs = true →
      (∀ b ∈ bs, ∀ y ∈ Frames.occ b.lo ++ Frames.occ b.hi, y ∈ N ∨ y ∈ c.binders.map (·.var)) →
      (∀ x ∈ c.binders.map (·.var), x ∈ bound ∨ x ∈ bs.map (·.var)) →
      (∀ x ∈ bound, (List.lookup x f.bound).isSome = true) →
      (∀ y ∈ N, y ∉ c.binders.map (·.var) → f.lookup y = ({ f with roots := rs } : RelFrame τ).lookup y) →
      ScopedAgree rs c f bs
  | [], bound, f, _, _, hall, hbd, hN => by
    intro r hr y hy
    by_cases hyv : y ∈ c.binders.map (·.var)
    · rcases hall y hyv with hb | hb
      · exact rootsAgree_of_bound (hbd y hb)
      · simp at hb
    · rcases hgc r hr y hy with hyN | hyv'
      · exact fun _ => hN y hyN hyv
      · exact absurd hyv' hyv
  | b :: bs, bound, f, hs, hocc, hall, hbd, hN => by
    simp only [scopedFrom, Bool.and_eq_true, List.all_eq_true] at hs
    obtain ⟨hb1, hs'⟩ := hs
    refine ⟨fun y hy => ?_, fun z => ?_⟩
    · by_cases hyv : y ∈ c.binders.map (·.var)
      · have hyn : y ∈ b.lo.names ++ b.hi.names := by
          rcases List.mem_append.1 hy with h | h
          · exact List.mem_append_left _ (Frames.occ_names h)
          · exact List.mem_append_right _ (Frames.occ_names h)
        have h1 := hb1 y hyn
        have hc : (c.binders.map (·.var)).contains y = true := List.contains_iff_mem.2 hyv
        have hyb : y ∈ bound := by
          cases hbc : bound.contains y
          · rw [hc, hbc] at h1
            simp at h1
          · exact List.contains_iff_mem.1 hbc
        exact rootsAgree_of_bound (hbd y hyb)
      · rcases hocc b List.mem_cons_self y hy with hyN | hyv'
        · exact fun _ => hN y hyN hyv
        · exact absurd hyv' hyv
    · apply scopedAgree_of rs c N hgc bs (b.var :: bound) (f.bind b.var z) hs'
      · exact fun b' hb' => hocc b' (List.mem_cons_of_mem _ hb')
      · intro x hx
        rcases hall x hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · simp only [List.map_cons, List.mem_cons] at h
          rcases h with h | h
          · rw [h]
            exact Or.inl List.mem_cons_self
          · exact Or.inr h
      · intro x hx
        rcases List.mem_cons.1 hx with h | h
        · exact lookup_bind_isSome (Or.inl h)
        · exact lookup_bind_isSome (Or.inr (hbd x h))
      · intro y hy hyv
        exact hN y hy hyv

/-- A scoped clause's roots agree where the frames agree at each name it
reads. -/
theorem statedAgree_of_names (rs : List (RootEntry τ)) (f : RelFrame τ) (s : Stated) (hs : s.scoped = true)
    (hn : ∀ y ∈ s.names, f.lookup y = ({ f with roots := rs } : RelFrame τ).lookup y) :
    StatedAgree rs f s := by
  cases s with
  | rel r =>
    intro y hy
    exact fun _ => hn y (RelSubst.relNames_names r y hy)
  | range c =>
    have hmem : ∀ y, y ∈ (c.binders.flatMap fun b => b.lo.names ++ b.hi.names) ++
        c.guards.flatMap Rel.names ++ c.concl.flatMap Rel.names →
        y ∉ c.binders.map (·.var) → y ∈ Stated.names (.range c) := by
      intro y hy hyv
      simp only [Stated.names, List.mem_filter, List.mem_eraseDups]
      refine ⟨hy, ?_⟩
      cases hcy : (c.binders.map (·.var)).contains y
      · rfl
      · exact absurd (List.contains_iff_mem.1 hcy) hyv
    refine scopedAgree_of rs c (Stated.names (.range c)) ?_ c.binders [] f hs ?_ ?_ ?_ ?_
    · intro r hr y hy
      by_cases hyv : y ∈ c.binders.map (·.var)
      · exact Or.inr hyv
      · refine Or.inl (hmem y ?_ hyv)
        have hy' : y ∈ r.names := RelSubst.relNames_names r y hy
        rcases List.mem_append.1 hr with hr | hr
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hy'⟩))
        · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hy'⟩)
    · intro b hb y hy
      by_cases hyv : y ∈ c.binders.map (·.var)
      · exact Or.inr hyv
      · refine Or.inl (hmem y ?_ hyv)
        have hy' : y ∈ b.lo.names ++ b.hi.names := by
          rcases List.mem_append.1 hy with h | h
          · exact List.mem_append_left _ (Frames.occ_names h)
          · exact List.mem_append_right _ (Frames.occ_names h)
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, hy'⟩))
    · exact fun x hx => Or.inr hx
    · intro x hx
      simp at hx
    · exact fun y hy _ => hn y hy

end Roots

/-! ## Retaining facts across transfers -/

section Stable

variable {τ : RelSetting} {f g : RelFrame τ}

theorem get?_of_same_root {s t : Store} (p : Place)
    (h : s.root? p.root = t.root? p.root) : s.get? p = t.get? p := by
  unfold Store.get?
  rw [h]

theorem constantsKept_of_entry (hf : ConstantsInStore τ f) (hg : ConstantsInStore τ g)
    (he : f.entry = g.entry) : ConstantsKept τ f.now g.now := by
  intro x ty k hx
  have h := (hf x ty k hx).1
  rw [he] at h
  exact h.symm.trans (hg x ty k hx).1

/-- A retained read can have a different store in its cursor when
it projects an unchanged constant. Its path and root content agree. -/
inductive StableRead {τ : RelSetting} : Option (ReadSoFar τ) → Option (ReadSoFar τ) → Prop where
  | same (o) : StableRead o o
  | placed (s t : Store) (p : Place) (ty : τ.Ty) (e : Bool)
      (h : s.root? p.root = t.root? p.root) :
      StableRead (τ := τ) (some (.place s p, ty, e)) (some (.place t p, ty, e))

namespace StableRead

variable {a b : Option (ReadSoFar τ)}

theorem present (h : StableRead a b) : a.isSome = b.isSome := by cases h <;> rfl

theorem value (h : StableRead a b) : relValueOf a = relValueOf b := by
  cases h with
  | same => rfl
  | placed s t p ty e hp => simp only [relValueOf, Option.bind_some, Cursor.value?, get?_of_same_root p hp]

theorem measure (h : StableRead a b) (m : String) : relMeasureOf τ m a = relMeasureOf τ m b := by
  cases h with
  | same => rfl
  | placed s t p ty e hp =>
    simp only [relMeasureOf, Cursor.measure, Cursor.value?, get?_of_same_root p hp]

theorem variant (h : StableRead a b) (neg : Bool) (v : String) :
    a.bind (RelSubst.isVOf τ neg v) = b.bind (RelSubst.isVOf τ neg v) := by
  cases h with
  | same => rfl
  | placed s t p ty e hp =>
    simp only [Option.bind_some, RelSubst.isVOf, Cursor.value?, get?_of_same_root p hp]

theorem flag (h : StableRead a b) : StableRead (a.map (relFlag true)) (b.map (relFlag true)) := by
  cases h with
  | same => exact .same _
  | placed s t p ty e hp => exact .placed s t p ty true hp

theorem part (h : StableRead a b) (parents : τ.Ty → Path) (sel : τ.Ty → Option Owned → Option (Nat × τ.Ty)) :
    StableRead (a.bind (RelSubst.partStep parents sel)) (b.bind (RelSubst.partStep parents sel)) := by
  cases h with
  | same => exact .same _
  | placed s t p ty e hp =>
    have hv : (Cursor.place s p).value? = (Cursor.place t p).value? := by
      simp only [Cursor.value?, get?_of_same_root p hp]
    simp only [Option.bind_some, RelSubst.partStep, hv]
    cases sel ty (Cursor.place t p).value? with
    | none => exact .same _
    | some res =>
      obtain ⟨i, u⟩ := res
      let q : Place := ⟨p.root, p.path ++ (parents ty ++ [i])⟩
      have hq : s.get? q = t.get? q := get?_of_same_root q hp
      simp only [Option.bind_some, Cursor.part, show s.get? ⟨p.root, p.path ++ (parents ty ++ [i])⟩ =
        t.get? ⟨p.root, p.path ++ (parents ty ++ [i])⟩ from hq]
      split
      · exact .placed s t q u e hp
      · exact .same _

theorem index (h : StableRead a b) (z : Int) :
    StableRead (a.bind (stepIndex τ z)) (b.bind (stepIndex τ z)) := by
  cases h with
  | same => exact .same _
  | placed s t p ty e hp =>
    rw [RelSubst.bind_index (σ := τ) z (some (.place s p, ty, e))
          (by rintro c u d he; cases he; intro s' hd hbad; cases hbad),
        RelSubst.bind_index (σ := τ) z (some (.place t p, ty, e))
          (by rintro c u d he; cases he; intro s' hd hbad; cases hbad)]
    exact (StableRead.placed (τ := τ) s t p ty e hp).part _ _

theorem subscript {t i : Term} {e : Bool} (hi : evalVal τ f i = evalVal τ g i)
    (ht : StableRead (readAt τ f e t) (readAt τ g e t)) :
    StableRead (readAt τ f e (.index t i)) (readAt τ g e (.index t i)) := by
  cases hz : (evalVal τ g i).bind Val.asInt with
  | none =>
    rw [rel_readAt_index_none τ f (by rw [hi]; exact hz), rel_readAt_index_none τ g hz]
    exact .same _
  | some z =>
    rw [rel_readAt_index_some τ f (by rw [hi]; exact hz), rel_readAt_index_some τ g hz]
    exact ht.index z

end StableRead

structure StableFrame (f g : RelFrame τ) : Prop where
  roots : f.roots = g.roots
  bound : f.bound = g.bound
  entry : ConstantsKept τ f.entry g.entry
  now : ConstantsKept τ f.now g.now

namespace StableFrame

theorem bind (h : StableFrame f g) (x : String) (z : Int) :
    StableFrame (f.bind x z) (g.bind x z) :=
  ⟨h.roots, congrArg ((x, z) :: ·) h.bound, h.entry, h.now⟩

theorem types (h : StableFrame f g) : f.tyOf = g.tyOf := by
  funext x
  simp only [RelFrame.tyOf, RelFrame.lookup, h.bound, h.roots]

theorem constant (h : StableFrame f g) (e : Bool) (x : String) :
    StableRead (constRead τ f e x) (constRead τ g e x) := by
  unfold constRead
  cases hc : τ.constant x with
  | none => exact .same _
  | some d =>
    obtain ⟨ty, k⟩ := d
    let p : Place := ⟨.constant x, []⟩
    let s := if e then f.entry else f.now
    let t := if e then g.entry else g.now
    have hp : s.root? p.root = t.root? p.root := by
      cases e
      · exact h.now x ty k hc
      · exact h.entry x ty k hc
    change StableRead (τ := τ) (if (s.get? p).isSome then some (.place s p, ty, false) else none)
      (if (t.get? p).isSome then some (.place t p, ty, false) else none)
    rw [get?_of_same_root p hp]
    split
    · exact .placed s t p ty false hp
    · exact .same _

theorem readName (h : StableFrame f g) (x : String) (e : Bool) :
    StableRead (readAt τ f e (.name x)) (readAt τ g e (.name x)) := by
  have hl : f.lookup x = g.lookup x := by simp only [RelFrame.lookup, h.roots]
  simp only [readAt, h.bound, hl]
  cases List.lookup x g.bound with
  | some => exact .same _
  | none =>
    cases g.lookup x with
    | some => exact .same _
    | none => exact h.constant e x

theorem valueName (h : StableFrame f g) (x : String) :
    evalVal τ f (.name x) = evalVal τ g (.name x) := by
  have hl : f.lookup x = g.lookup x := by simp only [RelFrame.lookup, h.roots]
  simp only [evalVal, h.bound, hl]
  cases List.lookup x g.bound with
  | some => rfl
  | none =>
    cases g.lookup x with
    | some => rfl
    | none =>
      generalize ha : constRead τ f false x = a
      generalize hb : constRead τ g false x = b
      have hc := h.constant false x
      rw [ha, hb] at hc
      cases hc with
      | same => rfl
      | placed s t p ty e hp => simp only [Cursor.value?, get?_of_same_root p hp]

mutual
theorem read (h : StableFrame f g) :
    ∀ (t : Term) (e : Bool), t.stable = true →
      StableRead (readAt τ f e t) (readAt τ g e t)
  | .name x, e, _ => h.readName x e
  | .entry t, _, hs => by
    rw [rel_readAt_entry, rel_readAt_entry]
    exact (read h t true hs).flag
  | .field t fl, e, hs => by
    rw [rel_readAt_field, rel_readAt_field, RelSubst.stepField_eq]
    exact (read h t e hs).part _ _
  | .payload t v fl, e, hs => by
    rw [rel_readAt_payload, rel_readAt_payload, RelSubst.stepPayload_eq]
    exact (read h t e hs).part _ _
  | .index t i, e, hs => by
    simp only [Term.stable, Bool.and_eq_true] at hs
    exact StableRead.subscript (val h i hs.2) (read h t e hs.1)
  | .deref _, _, hs => by simp [Term.stable] at hs
  | .lit .., _, _ | .flt .., _, _ | .measure .., _, _ | .row .., _, _
  | .add .., _, _ | .sub .., _, _ | .mul .., _, _ => by
    simp only [readAt]
    exact .same _

theorem val (h : StableFrame f g) :
    ∀ t : Term, t.stable = true → evalVal τ f t = evalVal τ g t
  | .name x, _ => h.valueName x
  | .lit .., _ => rfl
  | .flt .., _ => rfl
  | .entry t, hs => entryVal h t hs
  | .field t fl, hs => by
    rw [rel_evalVal_field, rel_evalVal_field, rel_readAt_field, rel_readAt_field, RelSubst.stepField_eq]
    exact ((read h t false hs).part _ _).value
  | .payload t v fl, hs => by
    rw [rel_evalVal_payload, rel_evalVal_payload, rel_readAt_payload, rel_readAt_payload,
        RelSubst.stepPayload_eq]
    exact ((read h t false hs).part _ _).value
  | .deref _, hs => by simp [Term.stable] at hs
  | .index t i, hs => by
    simp only [Term.stable, Bool.and_eq_true] at hs
    rw [rel_evalVal_index, rel_evalVal_index]
    exact (StableRead.subscript (val h i hs.2) (read h t false hs.1)).value
  | .measure t m, hs => by
    rw [rel_evalVal_measure, rel_evalVal_measure]
    exact (read h t false hs).measure m
  | .row r tys args, hs => by simp only [evalVal, h.types, vals h args hs]
  | .add a b, hs | .sub a b, hs | .mul a b, hs => by
    simp only [Term.stable, Bool.and_eq_true] at hs
    simp only [evalVal, val h a hs.1, val h b hs.2]

theorem entryVal (h : StableFrame f g) :
    ∀ t : Term, t.stable = true → evalVal τ f (.entry t) = evalVal τ g (.entry t)
  | .entry t, hs => by
    rw [rel_evalVal_entry_entry, rel_evalVal_entry_entry]
    exact entryVal h t hs
  | .measure t m, hs => by
    rw [rel_evalVal_entry_measure, rel_evalVal_entry_measure]
    exact (read h t true hs).measure m
  | .name x, _ => by
    rw [Frames.evalVal_entry_name, Frames.evalVal_entry_name]
    exact (h.readName x true).value
  | .field t fl, hs => by
    rw [rel_evalVal_entry_field, rel_evalVal_entry_field, rel_readAt_field, rel_readAt_field,
        RelSubst.stepField_eq]
    exact ((read h t true hs).part _ _).value
  | .payload t v fl, hs => by
    rw [rel_evalVal_entry_payload, rel_evalVal_entry_payload, rel_readAt_payload, rel_readAt_payload,
        RelSubst.stepPayload_eq]
    exact ((read h t true hs).part _ _).value
  | .deref _, hs => by simp [Term.stable] at hs
  | .index t i, hs => by
    simp only [Term.stable, Bool.and_eq_true] at hs
    rw [rel_evalVal_entry_index, rel_evalVal_entry_index]
    exact (StableRead.subscript (val h i hs.2) (read h t true hs.1)).value
  | .lit .., _ => by simp only [rel_evalVal_entry_lit]
  | .flt .., _ => by simp only [rel_evalVal_entry_flt]
  | .row .., _ => by simp only [rel_evalVal_entry_row]
  | .add .., _ => by simp only [rel_evalVal_entry_add]
  | .sub .., _ => by simp only [rel_evalVal_entry_sub]
  | .mul .., _ => by simp only [rel_evalVal_entry_mul]

theorem vals (h : StableFrame f g) :
    ∀ ts : Terms, ts.stable = true → evalVals τ f ts = evalVals τ g ts
  | .nil, _ => rfl
  | .cons t ts, hs => by
    simp only [Terms.stable, Bool.and_eq_true] at hs
    simp only [evalVals, val h t hs.1, vals h ts hs.2]
end

theorem rel (h : StableFrame f g) :
    ∀ r : Rel, r.stable = true → evalRel τ f r = evalRel τ g r
  | .truth1 k a, hs => by
    cases k with
    | bnot => simp only [evalRel, rel h a hs]
    | _ => rfl
  | .truth2 k a b, hs => by
    simp only [Rel.stable, Bool.and_eq_true] at hs
    cases k with
    | bnot => rfl
    | _ => simp only [evalRel, rel h a hs.1, rel h b hs.2]
  | .cmp _ a b, hs | .paired a b, hs => by
    simp only [Rel.stable, Bool.and_eq_true] at hs
    simp only [evalRel, h.val a hs.1, h.val b hs.2]
  | .defined q a b, hs => by
    simp only [Rel.stable, Bool.and_eq_true] at hs
    have hv := h.vals (.cons a (.cons b .nil)) (by simp [Terms.stable, hs.1, hs.2])
    simp only [evalRel, evalQuery, h.types, hv]
  | .isV t neg v, hs => by
    exact RelSubst.evalRel_isV_sim neg v rfl (by simp only [h.types]) (h.val t hs)
      ((h.read t false hs).variant neg v)
  | .unchanged _, hs => by simp [Rel.stable] at hs
  | .bare t, hs => by
    cases t with
    | row q tys args => simp only [evalRel, evalQuery, h.types, h.vals args hs]
    | _ => rfl

theorem definedIn (h : StableFrame f g) (t : Term) (hs : t.stable = true) :
    t.definedIn τ f = t.definedIn τ g := by
  unfold Term.definedIn
  rw [h.val t hs, (h.read t false hs).present]

mutual
theorem stable_norm (e : Bool) : ∀ t : Term, (t.normAt e).stable = t.stable
  | .lit .. => rfl
  | .flt .. => rfl
  | .name _ => by cases e <;> rfl
  | .entry t => stable_norm true t
  | .deref _ => rfl
  | .field t _ | .payload t _ _ | .measure t _ => stable_norm e t
  | .index a b => by simp only [Term.normAt, Term.stable, stable_norm e a, stable_norm false b]
  | .add a b | .sub a b | .mul a b => by
    simp only [Term.normAt, Term.stable, stable_norm e a, stable_norm e b]
  | .row _ _ ts => stable_norms ts

theorem stable_norms : ∀ ts : Terms, ts.normAt.stable = ts.stable
  | .nil => rfl
  | .cons t ts => by simp only [Terms.normAt, Terms.stable, stable_norm false t, stable_norms ts]
end

mutual
theorem stable_formed : ∀ t : Term, t.stable = true → t.formedReads.all Term.stable = true
  | .lit .., _ | .flt .., _ | .name _, _ => rfl
  | .entry t, h => by simp only [Term.formedReads, List.all_cons, h, List.all_nil, Bool.and_true]
  | .field t _, h | .payload t _ _, h | .measure t _, h => by
    simp only [Term.formedReads, List.all_append, List.all_cons, stable_formed t h,
      h, List.all_nil, Bool.and_true]
  | .deref _, h => by simp [Term.stable] at h
  | .index a b, h | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [Term.stable, Bool.and_eq_true] at h
    simp [Term.formedReads, stable_formed a h.1, stable_formed b h.2, Term.stable, h.1, h.2]
  | .row _ _ ts, h => stable_formeds ts h

theorem stable_formeds : ∀ ts : Terms, ts.stable = true → ts.formedReads.all Term.stable = true
  | .nil, _ => rfl
  | .cons t ts, h => by
    simp only [Terms.stable, Bool.and_eq_true] at h
    simp [Terms.formedReads, stable_formed t h.1, stable_formeds ts h.2]
end

theorem stable_reads (t : Term) (h : t.stable = true) : t.reads.all Term.stable = true :=
  stable_formed t.norm ((stable_norm false t).trans h)

theorem stable_rel_reads : ∀ r : Rel, r.stable = true → r.reads.all Term.stable = true
  | .truth1 _ r, h => stable_rel_reads r h
  | .truth2 _ a b, h => by
    simp only [Rel.stable, Bool.and_eq_true] at h
    simp [Rel.reads, stable_rel_reads a h.1, stable_rel_reads b h.2]
  | .cmp _ a b, h | .paired a b, h | .defined _ a b, h => by
    simp only [Rel.stable, Bool.and_eq_true] at h
    simp [Rel.reads, stable_reads a h.1, stable_reads b h.2]
  | .isV t _ _, h | .bare t, h => stable_reads t h
  | .unchanged _, h => by simp [Rel.stable] at h

theorem conclusion (h : StableFrame f g) (gs : List Rel) (r : Rel)
    (hg : ∀ a ∈ gs, a.stable = true) (hr : r.stable = true) :
    concludes τ f gs r ↔ concludes τ g gs r := by
  have hd : ∀ t ∈ gs.flatMap Rel.reads ++ r.reads, t.definedIn τ f = t.definedIn τ g := by
    intro t ht
    apply h.definedIn
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨a, ha, ht⟩ := List.mem_flatMap.1 ht
      exact List.all_eq_true.1 (stable_rel_reads a (hg a ha)) t ht
    · exact List.all_eq_true.1 (stable_rel_reads r hr) t ht
  have hg' := fun a ha => h.rel a (hg a ha)
  unfold concludes
  rw [h.rel r hr]
  constructor
  · intro H Hdef Hgs
    exact H (fun t ht => (hd t ht).trans (Hdef t ht)) (fun a ha => (hg' a ha).trans (Hgs a ha))
  · intro H Hdef Hgs
    exact H (fun t ht => (hd t ht).symm.trans (Hdef t ht)) (fun a ha => (hg' a ha).symm.trans (Hgs a ha))

theorem range (c : RangeClause) (hg : ∀ r ∈ c.guards, r.stable = true)
    (hc : ∀ r ∈ c.concl, r.stable = true) :
    ∀ (bs : List Binder) {f g : RelFrame τ}, StableFrame f g →
      bs.all (fun b => b.lo.stable && b.hi.stable) = true →
      (holdsFrom τ c f bs ↔ holdsFrom τ c g bs)
  | [], f, g, h, _ => by
    simp only [holdsFrom]
    constructor
    · exact fun H r hr => (h.conclusion c.guards r hg (hc r hr)).1 (H r hr)
    · exact fun H r hr => (h.conclusion c.guards r hg (hc r hr)).2 (H r hr)
  | b :: bs, f, g, h, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    have ih := fun z => range c hg hc bs (h.bind b.var z) hb.2
    simp only [holdsFrom, evalInt, h.val b.lo hb.1.1, h.val b.hi hb.1.2]
    constructor
    · rintro ⟨lo, hi, h1, h2, h3⟩
      exact ⟨lo, hi, h1, h2, fun z hz1 hz2 => (ih z).1 (h3 z hz1 hz2)⟩
    · rintro ⟨lo, hi, h1, h2, h3⟩
      exact ⟨lo, hi, h1, h2, fun z hz1 hz2 => (ih z).2 (h3 z hz1 hz2)⟩

theorem holds (h : StableFrame f g) :
    ∀ s : Stated, s.stable = true → (Holds τ f s ↔ Holds τ g s)
  | .rel r, hs => Iff.of_eq (congrArg (· = some true) (h.rel r hs))
  | .range c, hs => by
    simp only [Stated.stable, Bool.and_eq_true] at hs
    exact range c (List.all_eq_true.1 hs.1.2) (List.all_eq_true.1 hs.2) c.binders h hs.1.1

end StableFrame

/-- The target can have new bindings. Agreement on the old free names
includes the types and permits a changed store and arbitrary history. -/
theorem holds_stable (s : Stated) (hs : s.stable = true) (hsc : s.scoped = true)
    (hl : ∀ x ∈ s.names, f.lookup x = g.lookup x) (hb : f.bound = g.bound)
    (he : ConstantsKept τ f.entry g.entry) (hn : ConstantsKept τ f.now g.now) :
    Holds τ f s ↔ Holds τ g s := by
  have h : StableFrame { f with roots := g.roots } g := ⟨rfl, hb, he, hn⟩
  exact (holds_roots f g.roots s (statedAgree_of_names _ _ s hsc hl)).trans (h.holds s hs)

end Stable

/-! ## Ordered projections and physical writes -/

theorem get?_ofList : ∀ (xs : List (Option Owned)) (i : Nat),
    (Parts.ofList xs).get? i = xs[i]?
  | [], _ => by simp [Parts.ofList, Parts.get?]
  | none :: _, 0 | some _ :: _, 0 => rfl
  | none :: xs, i + 1 | some _ :: xs, i + 1 => get?_ofList xs i

theorem ofList_length : ∀ (xs : List (Option Owned)), (Parts.ofList xs).length = xs.length
  | [] => rfl
  | none :: xs | some _ :: xs => congrArg Nat.succ (ofList_length xs)

theorem projectSlots_length (s : Store) (es : List Place) :
    (projectSlots s es).length = es.length := by
  rw [projectSlots, ofList_length, List.length_map]

theorem projectRange_count (S : Store) (es : List Place) : (projectRange S es).partCount = es.length := by
  unfold projectRange Owned.partCount
  exact projectSlots_length S es

/-- An absent offset differs from a selected but vacant slot. -/
theorem projectSlots_get (s : Store) (es : List Place) (i : Nat) :
    (projectSlots s es).get? i = es[i]?.map (ownedAt s) := by
  rw [projectSlots, get?_ofList, List.getElem?_map]

theorem ownedAt_suffix (s : Store) (p : Place) (rest : Path) :
    ownedAt s ⟨p.root, p.path ++ rest⟩ = (ownedAt s p).bind (fun w => w.at? rest) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    cases rest with
    | nil => cases h : ownedAt s ⟨r, []⟩ <;> simp [h, Owned.at?]
    | cons i tail =>
      cases hr : s.root? r with
      | none => simp [ownedAt, Store.get?, hr]
      | some h =>
        cases h with
        | owned w =>
          simp only [List.nil_append, ownedAt, Store.get?, hr]
          change _ = w.at? (i :: tail)
          cases w.at? (i :: tail) <;> rfl
        | _ => simp [ownedAt, Store.get?, hr]
  | cons i path =>
    cases hr : s.root? r with
    | none => simp [ownedAt, Store.get?, hr]
    | some h =>
      cases h with
      | owned w =>
        have ha := rel_at?_append w (i :: path) rest
        rw [List.cons_append] at ha
        simp only [ownedAt, Store.get?, List.cons_append, hr, ha]
        cases w.at? (i :: path) with
        | none => rfl
        | some u =>
          simp only [Option.bind_some]
          change _ = u.at? rest
          cases u.at? rest <;> rfl
      | _ => simp [ownedAt, Store.get?, hr]

/-- Physical resolution of a logical read, including failure at either
the offset or the suffix. No assumption about the layout of the base. -/
theorem projectRange_at (s : Store) (es : List Place) (i : Nat) (rest : Path) :
    (projectRange s es).at? (i :: rest) =
      es[i]?.bind (fun p => ownedAt s ⟨p.root, p.path ++ rest⟩) := by
  simp only [projectRange, Owned.at?, projectSlots_get]
  cases es[i]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.bind_some, ownedAt_suffix]
    cases ownedAt s p <;> rfl

theorem projected_snapshot {s : Store} {es : List Place} {w : Owned}
    (hw : w = projectRange s es) (i : Nat) (rest : Path) :
    w.at? (i :: rest) = es[i]?.bind (fun p => ownedAt s ⟨p.root, p.path ++ rest⟩) := by
  rw [hw, projectRange_at]

/-- Places apart are distinct. -/
theorem placesApart_nodup : ∀ {es : List Place}, placesApart es = true → es.Nodup
  | [], _ => List.nodup_nil
  | p :: ps, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (ps.all (fun q => !p.overlaps q) && placesApart ps) = true from h)
    refine List.nodup_cons.2 ⟨fun hm => ?_, placesApart_nodup h2⟩
    have h3 := List.all_eq_true.1 h1 p hm
    have h4 : p.overlaps p = true := by simp [Place.overlaps, Place.covers, List.isPrefixOf_iff_prefix]
    rw [h4] at h3
    cases h3

/-- A write reconstructs every ancestor. Its target now has the supplied
optional content. No other path changes if neither path prefixes the other. -/
theorem setAt_reads : ∀ (rest : Path) (i : Nat) (w w' : Owned) (x : Option Owned),
    w.setAt (i :: rest) x = some w' →
    w'.at? (i :: rest) = x ∧ ∀ q : Path, ¬ (i :: rest) <+: q → ¬ q <+: (i :: rest) →
      w'.at? q = w.at? q :=
  Owned.setAt_reads

/-- Intra-root writes use precisely the part update used by a version.
A successful non-root write cannot install a reference. -/
theorem put_part {s t : Store} {r : Root} {i : Nat} {rest : Path} {h : Option Held}
    (hw : s.put ⟨r, i :: rest⟩ h = some t) :
    ∃ (x : Option Owned) (v v' : Owned), h = x.map Held.owned ∧ s.root? r = some (.owned v) ∧
      v.setAt (i :: rest) x = some v' ∧ t = s.setRoot r (some (.owned v')) := by
  cases hr : s.root? r with
  | none => simp [Store.put, hr] at hw
  | some old =>
    cases old with
    | owned v =>
      cases h with
      | none =>
        simp only [Store.put, hr] at hw
        obtain ⟨v', hx, ht⟩ := WinFacts.map_some hw
        exact ⟨none, v, v', rfl, rfl, hx, ht.symm⟩
      | some y =>
        cases y with
        | owned u =>
          simp only [Store.put, hr] at hw
          obtain ⟨v', hx, ht⟩ := WinFacts.map_some hw
          exact ⟨some u, v, v', rfl, rfl, hx, ht.symm⟩
        | _ => simp [Store.put, hr] at hw
    | _ => simp [Store.put, hr] at hw

theorem get?_put_self {s t : Store} {p : Place} {h : Option Held}
    (hw : s.put p h = some t) : t.get? p = h := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at hw
    rw [← Option.some.inj hw, Store.get?_root, Store.root?_setRoot_self]
  | cons i rest =>
    obtain ⟨x, v, v', he, _, hx, ht⟩ := put_part hw
    rw [ht, he]
    simp only [Store.get?, Store.root?_setRoot_self, (setAt_reads rest i v v' x hx).1]

theorem get?_put_apart {s t : Store} {p q : Place} {h : Option Held}
    (hw : s.put p h = some t) (ha : p.overlaps q = false) : t.get? q = s.get? q := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    have hne : q.root ≠ r := by
      intro he
      simp [Place.overlaps, Place.covers, he] at ha
    rw [Store.put_root] at hw
    rw [← Option.some.inj hw]
    exact Store.get?_setRoot_other _ _ hne
  | cons i rest =>
    obtain ⟨x, v, v', _, hr, hx, ht⟩ := put_part hw
    rw [ht]
    by_cases he : q.root = r
    · obtain ⟨r', tail⟩ := q
      change r' = r at he
      subst r'
      have h1 : ¬ (i :: rest) <+: tail := by
        intro hp
        have hc : (Place.mk r (i :: rest)).covers ⟨r, tail⟩ = true :=
          by simp [Place.covers, List.isPrefixOf_iff_prefix, hp]
        rw [Place.overlaps, hc] at ha
        contradiction
      have h2 : ¬ tail <+: (i :: rest) := by
        intro hp
        have hc : (Place.mk r tail).covers ⟨r, i :: rest⟩ = true :=
          by simp [Place.covers, List.isPrefixOf_iff_prefix, hp]
        rw [Place.overlaps, hc, Bool.or_true] at ha
        contradiction
      cases tail with
      | nil => exact False.elim (h2 ⟨i :: rest, rfl⟩)
      | cons j js =>
        have hq := (setAt_reads rest i v v' x hx).2 _ h1 h2
        simp only [Store.get?, Store.root?_setRoot_self, hr, hq]
    · exact Store.get?_setRoot_other _ _ he

theorem parts_set_length (i : Nat) (ps ps' : Parts) (x : Option Owned)
    (h : ps.set? i x = some ps') : ps.length = ps'.length := by
  induction i generalizing ps ps' with
  | zero =>
    cases ps <;> cases x <;> simp only [Parts.set?] at h <;> cases h <;> rfl
  | succ i ih =>
    cases ps with
    | nil => cases h
    | vacant rest =>
      rw [Parts.set?] at h
      obtain ⟨ys, hy, rfl⟩ := WinFacts.map_some h
      exact congrArg Nat.succ (ih rest ys hy)
    | full _ rest =>
      rw [Parts.set?] at h
      obtain ⟨ys, hy, rfl⟩ := WinFacts.map_some h
      exact congrArg Nat.succ (ih rest ys hy)

/-- The structural support of an observation is preserved at each
proper ancestor of a successful part update. -/
theorem setAt_shape {a b : Owned} {i : Nat} {rest : Path} {x : Option Owned}
    (h : a.setAt (i :: rest) x = some b) :
    a.tag? = b.tag? ∧ a.partCount = b.partCount := by
  cases a
  case agg hp tg ps =>
    cases rest with
    | nil =>
      rw [Owned.setAt] at h
      obtain ⟨ys, hy, rfl⟩ := WinFacts.map_some h
      exact ⟨rfl, parts_set_length i ps ys x hy⟩
    | cons k ks =>
      simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      next child hchild =>
        split at h
        next changed hchanged =>
          obtain ⟨ys, hy, rfl⟩ := WinFacts.map_some h
          exact ⟨rfl, parts_set_length i ps ys (some changed) hy⟩
        next => cases h
      next => cases h
  case keyed s =>
    simp only [Owned.setAt] at h
    repeat' split at h
    all_goals
      first
      | contradiction
      | obtain ⟨_, rfl, _⟩ := Sparse.set_spec h
        exact ⟨rfl, rfl⟩
  all_goals simp [Owned.setAt] at h

/-- Two values of one variant, or two key-set or map contents. A type's range
tells neither pair apart. -/
def SameVariant (a b : Owned) : Prop :=
  (∃ t, a.tag? = some t ∧ b.tag? = some t) ∨ ∃ m n, a = .keyed m ∧ b = .keyed n

/-- A value one of whose parts is set keeps its variant. -/
theorem setAt_tag {a b : Owned} {i : Nat} {rest : Path} {x : Option Owned} (h : a.setAt (i :: rest) x = some b) :
    SameVariant a b := by
  have h1 := (setAt_shape h).1
  cases a
  case agg hp tg ps => exact Or.inl ⟨tg, rfl, h1.symm⟩
  case keyed s =>
    simp only [Owned.setAt] at h
    repeat' split at h
    all_goals
      first
      | contradiction
      | obtain ⟨_, rfl, _⟩ := Sparse.set_spec h
        exact Or.inr ⟨_, _, rfl, rfl⟩
  all_goals simp [Owned.setAt] at h

/-- A keyed component with a child set keeps its default. -/
theorem setAt_numbers {m n : Sparse} {i : Nat} {rest : Path} {x : Option Owned}
    (h : (Owned.keyed m).setAt (i :: rest) x = some (.keyed n)) : n.numbers = m.numbers := by
  simp only [Owned.setAt] at h
  repeat' split at h
  all_goals
    first
    | contradiction
    | exact Sparse.set_numbers h n rfl

/-- The range of a type tells no two values of one variant apart. -/
theorem inRange_tag {σ : StateSetting} (ty : σ.Ty) {a b : Owned} (h : SameVariant a b) :
    inTypeRange σ (.owned a) ty = inTypeRange σ (.owned b) ty := by
  rcases h with ⟨t, ha, hb⟩ | ⟨m, n, rfl, rfl⟩
  · cases a
    case agg _ ta _ =>
      cases b
      case agg _ tb _ =>
        have h1 : ta = t := Option.some.inj ha
        have h2 : tb = t := Option.some.inj hb
        subst h1
        subst h2
        unfold inTypeRange
        rcases σ.range ty with _ | ⟨lo, hi⟩ <;> rcases σ.variants ty with _ | (_ | ⟨_, _⟩) <;> rfl
      all_goals simp [Owned.tag?] at hb
    all_goals simp [Owned.tag?] at ha
  · unfold inTypeRange
    rcases σ.range ty with _ | ⟨lo, hi⟩ <;> rcases σ.variants ty with _ | (_ | ⟨_, _⟩) <;> rfl

/-- What `formalAgreement` asks of the contents of a referent that is no
range. -/
theorem plainClause_iff {α : Type} {l : List α} {x y : Option Owned} {f : Owned → Bool} :
    (l.isEmpty || (x.isSome == y.isSome && x.all f && y.all f)) = true ↔
      (l ≠ [] → x.isSome = y.isSome ∧ x.all f = true ∧ y.all f = true) := by
  cases l with
  | nil => exact ⟨fun _ h => absurd rfl h, fun _ => rfl⟩
  | cons a l =>
    rw [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun h _ => ⟨h.1.1, h.1.2, h.2⟩, fun h =>
      have h' := h (List.cons_ne_nil _ _)
      ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩⟩

/-- Whether a formal observes anything does not depend on the content. -/
theorem observedEach_nil {σ : StateSetting} {st : State σ} {d : FormalReads} {memo : List (String × Option Held)}
    {entry : Store} {ty : σ.Ty} {w w' : Option Owned} (h : observedEach st d memo entry ty w = []) :
    observedEach st d memo entry ty w' = [] := by
  unfold observedEach at h ⊢
  dsimp only at h ⊢
  rw [List.map_eq_nil_iff] at h ⊢
  exact h

/-! ### Where a part can be set -/

theorem set?_isSome : ∀ (ps : Parts) (i : Nat) (x : Option Owned), (ps.set? i x).isSome = true ↔ i < ps.length
  | .nil, _, _ => by simp [Parts.set?, Parts.length]
  | .vacant _, 0, none | .vacant _, 0, some _ | .full _ _, 0, none | .full _ _, 0, some _ => by
    simp [Parts.set?, Parts.length]
  | .vacant r, i + 1, x | .full _ r, i + 1, x => by
    simp [Parts.set?, Parts.length, set?_isSome r i x]

theorem get?_lt : ∀ (ps : Parts) (i : Nat) (x : Option Owned), ps.get? i = some x → i < ps.length
  | .nil, _, _, h => by cases h
  | .vacant _, 0, _, _ | .full _ _, 0, _, _ => by simp [Parts.length]
  | .vacant r, i + 1, x, h | .full _ r, i + 1, x, h => by
    have h1 := get?_lt r i x h
    simp only [Parts.length]
    omega

/-- A write into an aggregate keeps its kind, its tag and its number of parts. -/
theorem setAt_agg {hp : Bool} {tg i : Nat} {ps : Parts} {rest : Path} {y : Option Owned} {b : Owned}
    (h : (Owned.agg hp tg ps).setAt (i :: rest) y = some b) :
    ∃ qs, b = .agg hp tg qs ∧ ps.length = qs.length := by
  cases rest with
  | nil =>
    rw [Owned.setAt] at h
    obtain ⟨ys, hy, rfl⟩ := WinFacts.map_some h
    exact ⟨ys, rfl, parts_set_length i ps ys y hy⟩
  | cons k ks =>
    simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next child hchild =>
      split at h
      next changed hchanged =>
        obtain ⟨ys, hy, rfl⟩ := WinFacts.map_some h
        exact ⟨ys, rfl, parts_set_length i ps ys (some changed) hy⟩
      next => cases h
    next => cases h

/-- A map's entry stays an entry after a write below it, so the map takes it. -/
theorem entry_set {s : Sparse} {k i : Nat} {rest : Path} {c d : Owned} {y : Option Owned} (hg : s.get k = some c)
    (hs : c.setAt (i :: rest) y = some d) : (s.set? k (some d)).isSome = true := by
  have some_entry : ∀ ps : Parts, 0 < ps.length → c = .agg false 1 ps → (s.set? k (some d)).isSome = true := by
    intro ps hl hc
    rw [hc] at hs
    obtain ⟨qs, hd, hq⟩ := setAt_agg hs
    rw [hd]
    cases qs with
    | nil =>
      rw [hq] at hl
      exact absurd hl (by simp [Parts.length])
    | vacant r => simp [Sparse.set?, Sparse.pack]
    | full v r => simp [Sparse.set?, Sparse.pack]
  cases hf : s.find? k with
  | none =>
    simp only [Sparse.get, hf, Sparse.unpack, Option.some.injEq] at hg
    cases kind : s.numbers with
    | map b =>
      rw [← hg, kind] at hs
      cases b <;> cases rest <;> simp [Sparse.absent, Owned.setAt, Parts.set?, Parts.get?] at hs
    | filled w =>
      rw [kind] at hg
      exact some_entry w.parts (by cases w <;> simp [EntryFill.parts, Parts.length]) hg.symm
  | some ps =>
    by_cases empty : ps = .nil
    · subst empty
      simp [Sparse.get, hf, Sparse.unpack] at hg
    simp only [Sparse.get, hf, Sparse.unpack_present empty, Option.some.injEq] at hg
    rcases Sparse.present_cases s.numbers ps with eq | ⟨eq, _⟩
    · exact some_entry ps (by cases ps with
        | nil => exact absurd rfl empty
        | _ => simp [Parts.length]) (hg.symm.trans eq)
    · rw [← hg, eq] at hs
      cases rest <;> simp [Owned.setAt, Parts.set?, Parts.get?] at hs

/-- A part can be set exactly where the value above it takes it. -/
theorem setAt_isSome : ∀ (q : Path) (w : Owned) (i : Nat) (y : Option Owned),
    (w.setAt (q ++ [i]) y).isSome = true ↔ ∃ c, w.at? q = some c ∧ (c.setAt [i] y).isSome = true
  | [], w, i, y => by simp [Owned.at?]
  | k :: q, w, i, y => by
    have hne : (q ++ [i]).isEmpty = false := by cases q <;> rfl
    cases w
    case agg hp tg ps =>
      simp only [List.cons_append, Owned.setAt, hne, Bool.false_eq_true, ↓reduceIte, Owned.at?]
      cases hg : ps.get? k with
      | none => simp
      | some x =>
        cases x with
        | none => simp
        | some c =>
          dsimp only
          rw [← setAt_isSome q c i y]
          cases hs : c.setAt (q ++ [i]) y with
          | none => simp
          | some c' =>
            simp only [Option.isSome_map, Option.isSome_some, iff_true]
            exact (set?_isSome ps k (some c')).2 (get?_lt ps k _ hg)
    case keyed s =>
      simp only [List.cons_append, Owned.setAt, hne, Bool.false_eq_true, ↓reduceIte, Owned.at?]
      cases hg : s.get k with
      | none => simp
      | some c =>
        dsimp only
        rw [← setAt_isSome q c i y]
        cases hs : c.setAt (q ++ [i]) y with
        | none => simp
        | some c' =>
          simp only [Option.isSome_some, iff_true]
          obtain ⟨j, r, he⟩ : ∃ j r, q ++ [i] = j :: r := by cases q <;> exact ⟨_, _, rfl⟩
          rw [he] at hs
          exact entry_set hg hs
    all_goals simp [Owned.setAt, Owned.at?]

/-- A part of an aggregate takes any content, and none. -/
theorem setAt_lt {c : Owned} {i : Nat} (h : i < c.partCount) (y : Option Owned) : (c.setAt [i] y).isSome = true := by
  cases c
  case agg hp tg ps => simpa [Owned.setAt, Owned.partCount, set?_isSome] using h
  all_goals simp [Owned.partCount] at h

theorem snoc_of_ne {q : Path} (h : q ≠ []) : ∃ q' i, q = q' ++ [i] :=
  ⟨q.dropLast, q.getLast h, (List.dropLast_concat_getLast h).symm⟩

/-- A part or an entry that holds a value can be left with none. -/
theorem setAt_of_at {w c : Owned} {q : Path} (hq : q ≠ []) (h : w.at? q = some c) :
    (w.setAt q none).isSome = true := by
  obtain ⟨q', i, rfl⟩ := snoc_of_ne hq
  rw [rel_at?_append] at h
  cases h1 : w.at? q' with
  | none => rw [h1] at h; cases h
  | some b =>
    rw [h1, Option.bind_some] at h
    refine (setAt_isSome q' w i none).2 ⟨b, h1, ?_⟩
    cases b
    case agg hp tg ps =>
      simp only [Owned.at?] at h
      cases hg : ps.get? i with
      | none => rw [hg] at h; cases h
      | some x => exact setAt_lt (c := .agg hp tg ps) (get?_lt ps i x hg) none
    case keyed s => simp [Owned.setAt, Sparse.set?, Sparse.pack]
    all_goals simp [Owned.at?] at h

theorem unmapped_iff {w : Owned} {q : Path} :
    w.unmapped q = true ↔ ∀ x r, q = x ++ r → r ≠ [] → ∀ m, w.at? x ≠ some (.keyed m) := by
  unfold Owned.unmapped
  rw [List.all_eq_true]
  constructor
  · rintro h x r rfl hr m hm
    have hl : 0 < r.length := List.length_pos_iff.2 hr
    have one := h x.length (List.mem_range.2 (by rw [List.length_append]; omega))
    rw [List.take_left, hm] at one
    cases one
  · intro h i hi
    have hd : q.drop i ≠ [] := by
      intro e
      have := congrArg List.length e
      rw [List.length_drop, List.length_nil] at this
      have := List.mem_range.1 hi
      omega
    have one := h (q.take i) (q.drop i) (List.take_append_drop i q).symm hd
    split
    · next m hm => exact absurd hm (one m)
    · rfl

theorem unmapped_nil (w : Owned) : w.unmapped [] = true := rfl

theorem partAt_unmapped {w : Owned} {q : Path} (h : w.partAt q = true) : w.unmapped q = true :=
  (Bool.and_eq_true_iff.1 h).2

theorem writeAt_clear {w : Owned} {q : Path} (h : w.unmapped q = true) (x : Option Owned) :
    w.writeAt q x = w.setAt q x := by
  unfold Owned.writeAt
  exact ite_eq_left h

theorem writeAt_some {w z : Owned} {q : Path} {x : Option Owned} (h : w.writeAt q x = some z) :
    w.unmapped q = true ∧ w.setAt q x = some z := by
  unfold Owned.writeAt at h
  split at h
  · next hc => exact ⟨hc, h⟩
  · cases h

/-- Where a path ends at a part of an aggregate, one content fits as another
does. -/
theorem setAt_any {w : Owned} {q : Path} {x : Option Owned} (hp : w.partAt q = true)
    (h : (w.setAt q x).isSome = true) (y : Option Owned) : (w.setAt q y).isSome = true := by
  cases q with
  | nil => cases w <;> simp [Owned.setAt] at h
  | cons k q =>
    obtain ⟨q', i, he⟩ := snoc_of_ne (List.cons_ne_nil k q)
    rw [he] at hp h ⊢
    obtain ⟨c, h1, h2⟩ := (setAt_isSome q' w i x).1 h
    refine (setAt_isSome q' w i y).2 ⟨c, h1, ?_⟩
    unfold Owned.partAt at hp
    replace hp := (Bool.and_eq_true_iff.1 hp).1
    rw [List.dropLast_concat, h1] at hp
    cases c
    case agg hp' tg ps =>
      exact setAt_lt (c := .agg hp' tg ps) (by simpa [Owned.setAt, Owned.partCount, set?_isSome] using h2) y
    all_goals simp at hp

theorem setAt_below {w c : Owned} {p t : Path} {y : Option Owned} (h : w.at? p = some c)
    (hs : (c.setAt t y).isSome = true) : (w.setAt (p ++ t) y).isSome = true := by
  cases t with
  | nil => cases c <;> simp [Owned.setAt] at hs
  | cons k t =>
    obtain ⟨t', i, he⟩ := snoc_of_ne (List.cons_ne_nil k t)
    rw [he] at hs ⊢
    obtain ⟨b, h1, h2⟩ := (setAt_isSome t' c i y).1 hs
    rw [← List.append_assoc]
    refine (setAt_isSome (p ++ t') w i y).2 ⟨b, ?_, h2⟩
    rw [rel_at?_append, h, Option.bind_some, h1]

/-- A walked path names a part a write can leave with no value. -/
theorem walk_part {idx : String → Option Int} : ∀ (path : SPath) (w : Owned) (ty : σ.Ty) (q : Path) (t : σ.Ty),
    path ≠ [] → walkPath σ idx w ty path = some (q, t) → (w.setAt q none).isSome = true
  | [], _, _, _, _, h, _ => absurd rfl h
  | s :: rest, w, ty, q, t, _, hw => by
    have hstep : ∀ (p : Path) (w' : Owned) (el : σ.Ty), p ≠ [] → w.at? p = some w' →
        (walkPath σ idx w' el rest).map (fun x => (p ++ x.1, x.2)) = some (q, t) →
          (w.setAt q none).isSome = true := by
      intro p w' el hp hat hm
      obtain ⟨⟨r, t1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hm
      cases h2
      cases rest with
      | nil =>
        simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at h1
        rw [← h1.1, List.append_nil]
        exact setAt_of_at hp hat
      | cons s' rest => exact setAt_below hat (walk_part (s' :: rest) w' el r t1 (List.cons_ne_nil _ _) h1)
    have hlast : ∀ (i : Nat) (el : σ.Ty),
        (if rest.isEmpty && decide (i < w.partCount) then some ([i], el) else none) = some (q, t) →
          (w.setAt q none).isSome = true := by
      intro i el hm
      split at hm
      · next hc =>
        cases hm
        exact setAt_lt (by simpa using (Bool.and_eq_true_iff.1 hc).2) none
      · cases hm
    cases s with
    | field f =>
      simp only [walkPath] at hw
      cases hf : σ.field ty f with
      | none => rw [hf] at hw; cases hw
      | some e =>
        obtain ⟨i, el⟩ := e
        rw [hf] at hw
        dsimp only at hw
        cases ha : w.at? [i] with
        | none => rw [ha] at hw; exact hlast i el hw
        | some w' => rw [ha] at hw; exact hstep [i] w' el (List.cons_ne_nil _ _) ha hw
    | payload vn f =>
      simp only [walkPath] at hw
      cases hv : σ.variants ty with
      | none => rw [hv] at hw; cases hw
      | some vs =>
        cases hf : σ.payloadField ty vn f with
        | none => rw [hv, hf] at hw; cases hw
        | some e =>
          obtain ⟨i, el⟩ := e
          rw [hv, hf] at hw
          dsimp only at hw
          split at hw
          · cases ha : w.at? [i] with
            | none => rw [ha] at hw; exact hlast i el hw
            | some w' => rw [ha] at hw; exact hstep [i] w' el (List.cons_ne_nil _ _) ha hw
          · cases hw
    | index x =>
      simp only [walkPath] at hw
      cases he : σ.element ty with
      | none => rw [he] at hw; cases hw
      | some el =>
        cases hz : idx x with
        | none => rw [he, hz] at hw; cases hw
        | some z =>
          rw [he, hz] at hw
          dsimp only at hw
          cases hk : σ.slot ty w z with
          | none => rw [hk] at hw; cases hw
          | some k =>
            rw [hk] at hw
            dsimp only at hw
            cases ha : w.at? (σ.toRelSetting.slotPath ty k) with
            | none =>
              rw [ha] at hw
              dsimp only at hw
              split at hw
              · next hc =>
                cases hw
                have h1 := (Bool.and_eq_true_iff.1 hc).2
                cases hb : w.at? (σ.slotsPath ty) with
                | none => rw [hb] at h1; cases h1
                | some b =>
                  rw [hb] at h1
                  exact (setAt_isSome _ w k none).2 ⟨b, hb, setAt_lt (by simpa using h1) none⟩
              · cases hw
            | some w' =>
              rw [ha] at hw
              exact hstep _ w' el (by unfold RelSetting.slotPath; simp) ha hw

/-- Inside a version, sibling separation is needed for the descriptor
words as well as the final part. This also preserves failed lookups. -/
theorem layout_setAt (laws : StateLaws σ) (ty : σ.Ty) (query : LayoutQuery)
    {a b : Owned} {i : Nat} {rest : Path} {x : Option Owned}
    (h : a.setAt (i :: rest) x = some b)
    (apart : ∀ q ∈ layoutPaths σ ty a query, ¬ (i :: rest) <+: q ∧ ¬ q <+: (i :: rest)) :
    SameLayout σ ty a b query := by
  obtain ⟨tag, size⟩ := setAt_shape h
  apply laws.layout_stable ty a b query tag size
  intro q hq
  exact ((setAt_reads rest i a b x h).2 q (apart q hq).1 (apart q hq).2).symm

/-- At a physical base, use the actual addresses of the support words.
The shape evidence comes from setAt_shape for a write below the base
and from get?_put_apart for a disjoint write. -/
theorem layout_put (laws : StateLaws σ) (ty : σ.Ty) (query : LayoutQuery)
    {s t : Store} {p base : Place} {h : Option Held} {a b : Owned}
    (hw : s.put p h = some t) (ha : ownedAt s base = some a) (hb : ownedAt t base = some b)
    (tag : a.tag? = b.tag?) (size : a.partCount = b.partCount)
    (apart : ∀ q ∈ layoutPaths σ ty a query, p.overlaps ⟨base.root, base.path ++ q⟩ = false) :
    SameLayout σ ty a b query := by
  apply laws.layout_stable ty a b query tag size
  intro q hq
  have he : ownedAt t ⟨base.root, base.path ++ q⟩ = ownedAt s ⟨base.root, base.path ++ q⟩ := by
    simp only [ownedAt, get?_put_apart hw (apart q hq)]
  rw [ownedAt_suffix t base q, ownedAt_suffix s base q, ha, hb] at he
  exact he.symm

/-- A write through offset i and a suffix updates that same logical
observation. The old version need only support the path. Its other
slots need not agree with the current storage. -/
theorem projectRange_put_self {s t : Store} {es : List Place} {i : Nat}
    {q : Place} {rest : Path} {x : Option Owned} {old next : Owned}
    (hq : es[i]? = some q)
    (hw : s.put ⟨q.root, q.path ++ rest⟩ (x.map Held.owned) = some t)
    (hv : old.setAt (i :: rest) x = some next) :
    next.at? (i :: rest) = (projectRange t es).at? (i :: rest) := by
  rw [(setAt_reads rest i old next x hv).1, projectRange_at, hq, Option.bind_some]
  unfold ownedAt
  rw [get?_put_self hw]
  cases x <;> rfl

theorem projectRange_put_apart {s t : Store} {p : Place} {h : Option Held}
    (hw : s.put p h = some t) (es : List Place) (i : Nat) (rest : Path)
    (ha : ∀ q, es[i]? = some q → p.overlaps ⟨q.root, q.path ++ rest⟩ = false) :
    (projectRange t es).at? (i :: rest) = (projectRange s es).at? (i :: rest) := by
  rw [projectRange_at, projectRange_at]
  cases hi : es[i]? with
  | none => rfl
  | some q => simp only [Option.bind_some, ownedAt, get?_put_apart hw (ha q hi)]


/-- Agreement survives a disjoint update even if the observed
suffix was absent. The two prefix exclusions concern the paths
inside one version. Physical separation is a separate L4 premise. -/
theorem projectRange_preserved {s t : Store} {p : Place} {x : Option Owned}
    {old next : Owned} {es : List Place} {i j : Nat} {rest tail : Path}
    (hw : s.put p (x.map Held.owned) = some t)
    (hv : old.setAt (i :: rest) x = some next)
    (ha : ∀ q, es[j]? = some q → p.overlaps ⟨q.root, q.path ++ tail⟩ = false)
    (h1 : ¬ (i :: rest) <+: (j :: tail)) (h2 : ¬ (j :: tail) <+: (i :: rest))
    (h : old.at? (j :: tail) = (projectRange s es).at? (j :: tail)) :
    next.at? (j :: tail) = (projectRange t es).at? (j :: tail) := by
  rw [(setAt_reads rest i old next x hv).2 _ h1 h2, h, projectRange_put_apart hw es j tail ha]

/-- A complete snapshot implies agreement for each descriptor. -/
theorem observed_snapshot (st : State σ) (d : FormalReads)
    (memo : List (String × Option Held)) (entry : Store) (ty : σ.Ty)
    {ver : String} {h : Held} (he : contentValue memo ver = captureContents entry h) :
    observed st d memo entry ty (captureContents entry h) =
      observed st d memo entry ty (contentValue memo ver) := by rw [he]

/-- Replacing or extending the memo leaves the call's indices alone
when the entry types and values are the same. -/
theorem frozenIndex_eq {st st' : State σ} {memo memo' : List (String × Option Held)}
    {d : FormalReads} (entry : Store)
    (hp : ∀ x ∈ d.params, st.tyOf (entryVerName x) = st'.tyOf (entryVerName x) ∧
      contentIn memo (entryVerName x) = contentIn memo' (entryVerName x)) :
    frozenIndex st entry memo d = frozenIndex st' entry memo' d := by
  let τ : RelSetting := { σ.toRelSetting with History := Unit, refValid := fun _ _ => true }
  let arg := fun (t : State σ) (m : List (String × Option Held)) (x : String) =>
    match t.tyOf (entryVerName x), contentIn m (entryVerName x) with
    | some ty, some h => some ({ name := x, root := .binding ([], 0) x, held := h, ty } : RootEntry τ)
    | _, _ => none
  have he : ∀ xs : List String, xs ⊆ d.params →
      xs.filterMap (arg st memo) = xs.filterMap (arg st' memo') := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro sub
      obtain ⟨ht, hv⟩ := hp x (sub List.mem_cons_self)
      have hx : arg st memo x = arg st' memo' x := by simp only [arg, ht, hv]
      rw [List.filterMap_cons, List.filterMap_cons, hx,
        ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))]
  let evaluate := fun (roots : List (RootEntry τ)) (t : Term) =>
    evalInt τ { entry, now := entry, history := (), roots } t
  exact congrArg evaluate (he d.params (fun _ hx => hx))

/-- Use the old argument, capture and snapshot lookups, and just the
selected version's content. Neither unrelated entries nor unselected
join inputs enter the comparison. -/
theorem formalAgreement_of_lookups {st st' : State σ}
    {memo memo' : List (String × Option Held)} {d : FormalReads} {entry now : Store}
    {root ver ver' : String} {p : Place}
    (hp : ∀ x ∈ d.params, st.tyOf (entryVerName x) = st'.tyOf (entryVerName x) ∧
      contentIn memo (entryVerName x) = contentIn memo' (entryVerName x))
    (hc : contentIn memo d.capture = contentIn memo' d.capture)
    (hb : contentIn memo (entryVerName d.parameter) = contentIn memo' (entryVerName d.parameter))
    (he : contentValue memo (entryVerName root) = contentValue memo' (entryVerName root))
    (hv : contentValue memo ver = contentValue memo' ver')
    (ht : st.tyOf (entryVerName root) = st'.tyOf (entryVerName root))
    (hu : st.tyOf ver = st'.tyOf ver')
    (h₁ : st'.isVer (entryVerName root) = true) (h₂ : st'.isVer ver' = true)
    (h : formalAgreement st d memo entry now root ver p = true) :
    formalAgreement st' d memo' entry now root ver' p = true := by
  have hi := frozenIndex_eq (d := d) entry hp
  unfold formalAgreement at h ⊢
  cases h₃ : st.isVer (entryVerName root) <;> cases h₄ : st.isVer ver <;>
    simp only [observedEach, hi, hc, hb, he, hv, ht, hu, h₁, h₂, h₃, h₄,
      Bool.false_and, Bool.true_and] at h ⊢
  all_goals first
    | exact h
    | contradiction
    | split at h <;> contradiction

/-- The current version in the preceding lemma can be the version
selected by a joined node. -/
theorem joined_content (st : State σ) (v : SValuation) (memo : List (String × Option Held))
    {j ver : String} {ins : List String} {i : Nat} (name : String) (ty : σ.Ty)
    (hj : v.took j = some i) (hv : ins[i]? = some ver) :
    evalNode σ v memo st.tyOf ⟨name, .ver (.joined j ins), ty⟩ = contentIn memo ver := by
  simp only [evalNode, nodeContent, hj, hv]

/-! ## Facts in a larger state -/

theorem frameEntry_name {memo : List (String × Option Held)} {n : SNode σ} {e : RootEntry σ.toRelSetting}
    (h : frameEntry σ memo n = some e) : e.name = n.name := by
  unfold frameEntry at h
  split at h
  · obtain ⟨d, hd⟩ := option_map_some _ _ e h
    rw [← hd]
  · cases h

theorem frameEntry_eq {memo memo' : List (String × Option Held)} (n : SNode σ)
    (h : contentIn memo n.name = contentIn memo' n.name) : frameEntry σ memo n = frameEntry σ memo' n := by
  unfold frameEntry frameHeld
  rw [h]

theorem find?_filterMap_none (memo : List (String × Option Held)) (y : String) :
    ∀ (ns : List (SNode σ)), (∀ k ∈ ns, k.name ≠ y) →
      (ns.filterMap (frameEntry σ memo)).find? (·.name == y) = none
  | [], _ => rfl
  | k :: ks, h => by
    have ih := find?_filterMap_none memo y ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    have hk : (k.name == y) = false := by simpa using h k List.mem_cons_self
    cases he : frameEntry σ memo k with
    | none => simp only [List.filterMap_cons, he, ih]
    | some e =>
      have hen : e.name = k.name := frameEntry_name he
      simp only [List.filterMap_cons, he, List.find?_cons, hen, hk, ih]

/-- Among nodes with distinct names, a name's root in the frame of the
nodes' values is the one the node of that name gives. -/
theorem find?_filterMap_name (memo : List (String × Option Held)) :
    ∀ (ns : List (SNode σ)), noRepeat (ns.map (·.name)) = true → ∀ y : String,
      (ns.filterMap (frameEntry σ memo)).find? (·.name == y) = (ns.find? (·.name == y)).bind (frameEntry σ memo)
  | [], _, _ => rfl
  | m :: rest, hnr, y => by
    obtain ⟨hm, hnr'⟩ := noRepeat_cons hnr
    have ih := find?_filterMap_name memo rest hnr' y
    cases hmy : m.name == y
    · cases he : frameEntry σ memo m with
      | none => simp only [List.filterMap_cons, he, List.find?_cons, hmy, ih]
      | some e =>
        have hen : e.name = m.name := frameEntry_name he
        simp only [List.filterMap_cons, he, List.find?_cons, hen, hmy, ih]
    · have hmy' : m.name = y := beq_iff_eq.1 hmy
      have hnone := find?_filterMap_none memo y rest
        (fun k hk hky => ne_of_noRepeat hm hk (hky.trans hmy'.symm))
      cases he : frameEntry σ memo m with
      | none => simp only [List.filterMap_cons, he, List.find?_cons, hmy, hnone, Option.bind]
      | some e =>
        have hen : e.name = m.name := frameEntry_name he
        simp only [List.filterMap_cons, he, List.find?_cons, hen, hmy, Option.bind]

theorem frame_lookup {st : State σ} (memo : List (String × Option Held)) (entry now : Store)
    (history : σ.History) (hnr : noRepeat (st.nodes.map (·.name)) = true) (y : String) :
    (frameOf σ st memo entry now history).lookup y = (st.node? y).bind (frameEntry σ memo) :=
  find?_filterMap_name memo st.nodes hnr y

theorem has_of_isVal {st : State σ} {x : String} (h : st.isVal x = true) : st.has x = true := by
  unfold State.isVal at h
  unfold State.has
  cases hn : st.node? x with
  | none => rw [hn] at h; simp at h
  | some n => rfl

theorem node_of_has {st : State σ} {x : String} (h : st.has x = true) : ∃ n ∈ st.nodes, n.name = x := by
  unfold State.has State.node? at h
  cases hf : st.nodes.find? (·.name == x) with
  | none => rw [hf] at h; simp at h
  | some n => exact ⟨n, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- A name a state has has a type. -/
theorem tyOf_of_has {st : State σ} {x : String} (h : st.has x = true) : ∃ ty, st.tyOf x = some ty :=
  tyOf_of_node (node_of_has h)

theorem node?_none_of_has {st : State σ} {x : String} (h : st.has x = false) : st.node? x = none := by
  unfold State.has at h
  cases hn : st.node? x with
  | none => rfl
  | some n => rw [hn] at h; simp at h

/-- The frames of two well-formed states' values, the first's nodes nodes of
the second, agree at a name that is a node of the first or of neither. -/
theorem lookup_sub (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) (entry now : Store)
    (history : σ.History) (y : String) (hy : st.has y = true ∨ st'.has y = false) :
    (frameOf σ st (evalAll σ v st) entry now history).lookup y =
      (frameOf σ st' (evalAll σ v st') entry now history).lookup y := by
  obtain ⟨hnr, _, _, _⟩ := wf_parts hw
  obtain ⟨hnr', _, _, _⟩ := wf_parts hw'
  rw [frame_lookup _ _ _ _ hnr, frame_lookup _ _ _ _ hnr']
  rcases hy with hy | hy
  · obtain ⟨n, hn, hne⟩ := node_of_has hy
    rw [← hne, node?_of_mem hnr hn, node?_of_mem hnr' (hsub n hn)]
    exact (frameEntry_eq n (content_sub v hw hw' hsub n hn).symm)
  · have hy0 : st.has y = false := by
      cases hh : st.has y
      · rfl
      · obtain ⟨n, hn, hne⟩ := node_of_has hh
        have h' : st'.has y = true := by
          unfold State.has
          rw [← hne, node?_of_mem hnr' (hsub n hn)]
          all_goals rfl
        rw [h'] at hy
        cases hy
    rw [node?_none_of_has hy0, node?_none_of_has hy]
    rfl

/-- A name a fact of a well-formed state reads is a node of it, or a named
const no node of a well-formed state has. -/
theorem fact_name_cases {st st' : State σ} (hw' : st'.WellFormed = true) {s : Stated}
    (hrv : st.readsValues s = true) : ∀ y ∈ s.names, st.has y = true ∨ st'.has y = false := by
  intro y hy
  have h := List.all_eq_true.1 hrv y hy
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hc, _⟩
  · exact Or.inl (has_of_isVal h)
  · refine Or.inr ?_
    cases hh : st'.has y
    · rfl
    · obtain ⟨n, hn, hne⟩ := node_of_has hh
      have hnone := (wf_parts hw').2.2.1 n hn
      rw [hne] at hnone
      rw [Option.isNone_iff_eq_none.1 hnone] at hc
      simp at hc

/-- A fact of a well-formed state means the same in the frame of its values
and in that of a larger well-formed state's values. -/
theorem holds_sub (v : SValuation) {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes) (entry now : Store)
    (history : σ.History) (s : Stated) (hrv : st.readsValues s = true) (hsc : s.scoped = true) :
    Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) s ↔
      Holds σ.toRelSetting (frameOf σ st' (evalAll σ v st') entry now history) s := by
  have hn : ∀ y ∈ s.names, (frameOf σ st (evalAll σ v st) entry now history).lookup y =
      ({ frameOf σ st (evalAll σ v st) entry now history with
          roots := (frameOf σ st' (evalAll σ v st') entry now history).roots } :
        RelFrame σ.toRelSetting).lookup y :=
    fun y hy => lookup_sub v hw hw' hsub entry now history y (fact_name_cases hw' hrv y hy)
  exact holds_roots (frameOf σ st (evalAll σ v st) entry now history)
    (frameOf σ st' (evalAll σ v st') entry now history).roots s (statedAgree_of_names _ _ s hsc hn)


private theorem lookup_of_agreement {st : State σ} (hw : st.WellFormed = true)
    {v w : SValuation} (hc : KeepsInputs st v w)
    (entry now entry' now' : Store) (history history' : σ.History) :
    ∀ x, (frameOf σ st (evalAll σ v st) entry now history).lookup x =
      (frameOf σ st (evalAll σ w st) entry' now' history').lookup x := by
  intro x
  rw [frame_lookup _ _ _ _ (wf_parts hw).1, frame_lookup _ _ _ _ (wf_parts hw).1]
  unfold State.node?
  cases h : st.nodes.find? (·.name == x) with
  | none => rfl
  | some n => exact frameEntry_eq n (hc n (List.mem_of_find?_eq_some h))

/-- A transfer retaining carried forms needs their actual old witness.
A join instead proves its newly carried forms with its bounds. -/
theorem carriedHold_of_agreement {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ st'.nodes)
    (hforms : st'.carried ⊆ st.carried)
    {v w : SValuation} {entry now entry' now' : Store} {history history' : σ.History}
    (hc : KeepsInputs st v w) (he : ConstantsKept σ.toRelSetting entry entry')
    (hn : ConstantsKept σ.toRelSetting now now') (hf : CarriedHold σ st v entry now history) :
    CarriedHold σ st' w entry' now' history' := by
  intro c hmem
  have hm := hforms hmem
  have hcheck : c.rel.stable = true ∧ st.readsValues (.rel c.rel) = true := by
    simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
    exact hw.2.2.1.1 c hm
  apply (holds_sub w hw hw' hsub entry' now' history' (.rel c.rel) hcheck.2 rfl).1
  have hl := lookup_of_agreement hw hc entry now entry' now' history history'
  exact (holds_stable (f := frameOf σ st (evalAll σ v st) entry now history)
    (g := frameOf σ st (evalAll σ w st) entry' now' history')
    (.rel c.rel) hcheck.1 rfl (fun x _ => hl x) rfl he hn).1 (hf c hm)

/-- A protected occurrence keeps the same interpretation across store
changes and extensions, including views with only node uniqueness proved. -/
theorem exitDefined_of_agreement {st T : State σ} (hw : st.WellFormed = true)
    (unique : noRepeat (T.nodes.map (·.name)) = true)
    (sub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    {v w : SValuation}
    (agree : ∀ n ∈ st.nodes, contentIn (evalAll σ w T) n.name = contentIn (evalAll σ v st) n.name)
    {f : Fact} (hf : f ∈ st.facts) :
    f.exitDefined σ T (evalAll σ w T) = f.exitDefined σ st (evalAll σ v st) := by
  unfold Fact.exitDefined
  cases hd : f.backExit with
  | none => rfl
  | some d =>
    have src : st.factSourceOk f = true := by
      simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
      exact (hw.2.1.2 f hf).2.2
    unfold State.factSourceOk at src
    rw [hd] at src
    have named : ∀ x ∈ d.names, st.isVal x = true :=
      List.all_eq_true.1 (Bool.and_eq_true_iff.mp src).2
    have eq : d.read σ (contentIn (evalAll σ w T)) T.tyOf =
        d.read σ (contentIn (evalAll σ v st)) st.tyOf := by
      apply BackExit.read_congr
      · intro x hx
        obtain ⟨n, hn, rfl⟩ := node_of_has (has_of_isVal (named x hx))
        exact agree n hn
      · intro x hx
        obtain ⟨n, hn, rfl⟩ := node_of_has (has_of_isVal (named x hx))
        rw [tyOf_of_mem unique (sub n hn), tyOf_of_mem (wf_parts hw).1 hn]
    exact congrArg Option.isSome eq

/-- Transport already published facts to a new valuation and arrival.
Only the old nodes need matching contents. A change in a join choice is
harmless when every active old fact was active before the change. -/
theorem factsHold_of_agreement {st : State σ} (hw : st.WellFormed = true)
    {v w : SValuation} {entry now entry' now' : Store} {history history' : σ.History}
    (hc : ∀ n ∈ st.nodes, contentIn (evalAll σ v st) n.name = contentIn (evalAll σ w st) n.name)
    (ha : ∀ fact ∈ st.facts, w.holds fact.cond = true → v.holds fact.cond = true)
    (he : ConstantsKept σ.toRelSetting entry entry') (hn : ConstantsKept σ.toRelSetting now now')
    (hf : FactsHold σ st v entry now history) : FactsHold σ st w entry' now' history' := by
  let f := frameOf σ st (evalAll σ v st) entry now history
  let g := frameOf σ st (evalAll σ w st) entry' now' history'
  have hl : ∀ x, f.lookup x = g.lookup x :=
    lookup_of_agreement hw hc entry now entry' now' history history'
  intro fact hmem hactive
  obtain ⟨hbody, hty, exitOk⟩ := hf fact hmem (ha fact hmem hactive)
  have hsc := ((wf_parts hw).2.2.2 fact hmem).2
  have hs : fact.stated.stable = true := by
    simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
    exact (hw.2.1.2 fact hmem).2.1
  constructor
  · intro hsel
    apply (holds_stable (f := f) (g := g) fact.stated hs hsc (fun x _ => hl x) rfl he hn).1
    apply hbody
    unfold Fact.Selected at hsel ⊢
    cases hr : fact.route with
    | none => trivial
    | some p =>
      obtain ⟨x, tag⟩ := p
      rw [hr] at hsel
      exact (holds_stable (f := f) (g := g) (routeTest x tag) rfl rfl
        (fun y _ => hl y) rfl he hn).2 hsel
  · refine ⟨?_, (exitDefined_of_agreement hw (wf_parts hw).1 (fun _ h => h)
      (v := v) (w := w) (fun n hn => (hc n hn).symm) hmem).trans exitOk⟩
    intro ht x hx hv
    obtain ⟨n, hmem, rfl⟩ := node_of_has (has_of_isVal hv)
    rw [← hc n hmem]
    exact hty ht n.name hx hv

/-! ## Extending a state -/

theorem extendsWhere_refl (P : SValuation → Prop) (st : State σ) : State.ExtendsWhere P st st :=
  ⟨fun _ h => h, fun f hf => ⟨f, hf, rfl, rfl, rfl, rfl, fun _ _ h => h⟩, fun e he => ⟨e, he, rfl, fun _ _ h => h⟩⟩

theorem extendsWhere_trans {P : SValuation → Prop} {a b c : State σ} (h1 : State.ExtendsWhere P a b)
    (h2 : State.ExtendsWhere P b c) : State.ExtendsWhere P a c := by
  refine ⟨fun n hn => h2.1 n (h1.1 n hn), fun f hf => ?_, fun e he => ?_⟩
  · obtain ⟨f1, hf1, hs1, hr1, ht1, hb1, hc1⟩ := h1.2.1 f hf
    obtain ⟨f2, hf2, hs2, hr2, ht2, hb2, hc2⟩ := h2.2.1 f1 hf1
    exact ⟨f2, hf2, hs2.trans hs1, hr2.trans hr1, ht2.trans ht1, hb2.trans hb1, fun v hv hc => hc2 v hv (hc1 v hv hc)⟩
  · obtain ⟨e1, he1, hs1, hc1⟩ := h1.2.2 e he
    obtain ⟨e2, he2, hs2, hc2⟩ := h2.2.2 e1 he1
    exact ⟨e2, he2, hs2.trans hs1, fun v hv hc => hc2 v hv (hc1 v hv hc)⟩

theorem extends_refl (st : State σ) : st.Extends st :=
  ⟨extendsWhere_refl _ st, by intro a ha; exact ha⟩

theorem extends_trans {a b c : State σ} (h1 : a.Extends b) (h2 : b.Extends c) : a.Extends c :=
  ⟨extendsWhere_trans h1.1 h2.1, by intro x hx; exact h2.2 (h1.2 hx)⟩

/-- A name that is a value of a state is the name of a value node of it. -/
theorem isVal_mem {st : State σ} {x : String} (h : st.isVal x = true) :
    ∃ n ∈ st.nodes, n.name = x ∧ ∃ sv, n.kind = .val sv := by
  unfold State.isVal State.node? at h
  cases hf : st.nodes.find? (·.name == x) with
  | none => rw [hf] at h; simp at h
  | some n =>
    rw [hf] at h
    refine ⟨n, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
    obtain ⟨nm, kind, ty⟩ := n
    cases kind with
    | val sv => exact ⟨sv, rfl⟩
    | ver _ => simp at h

/-- The name of a value node of a state whose names are distinct is a value
of it. -/
theorem isVal_of_node {st : State σ} {n : SNode σ} {sv : SVal} (hnr : noRepeat (st.nodes.map (·.name)) = true)
    (hn : n ∈ st.nodes) (hk : n.kind = .val sv) : st.isVal n.name = true := by
  unfold State.isVal
  rw [node?_of_mem hnr hn]
  obtain ⟨nm, kind, ty⟩ := n
  cases hk
  rfl

/-- Under `State.ExtendsWhere`, the smaller state's facts hold wherever
the larger state's facts hold. Each active type fact of the smaller state
names values with contents in both states. -/
theorem factsHold_of_extends {P : SValuation → Prop} {st st' : State σ} (hw : st.WellFormed = true)
    (hw' : st'.WellFormed = true) (hx : State.ExtendsWhere P st st') {v : SValuation} (hP : P v)
    {entry now : Store} {history : σ.History} (h : FactsHold σ st' v entry now history) :
    FactsHold σ st v entry now history := by
  intro fact hf hc
  obtain ⟨f', hf', hst, hsrc, hroute, hback, hcond⟩ := hx.2.1 fact hf
  obtain ⟨h1, h2, exitOk⟩ := h f' hf' (hcond v hP hc)
  rw [hst] at h1
  have hfs := (wf_parts hw).2.2.2 fact hf
  refine ⟨fun hsel => (holds_sub v hw hw' hx.1 entry now history fact.stated hfs.1 hfs.2).2
    (h1 ?_), ?_⟩
  · have hr : st.routeReads fact.route = true := by
      simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
      exact (hw.2.1.2 fact hf).1
    unfold Fact.Selected at hsel ⊢
    rw [hroute]
    cases he : fact.route with
    | none => trivial
    | some p =>
      obtain ⟨x, tag⟩ := p
      rw [he] at hsel hr
      simp only [State.routeReads, Bool.and_eq_true] at hr
      exact (holds_sub v hw hw' hx.1 entry now history (routeTest x tag) hr.2 rfl).1 hsel
  have same := exitDefined_of_agreement hw (wf_parts hw').1 hx.1 (content_sub v hw hw' hx.1) hf
  refine ⟨?_, same.symm.trans (by
    unfold Fact.exitDefined at exitOk ⊢
    rw [hback] at exitOk
    exact exitOk)⟩
  intro hty x hxn hval
  obtain ⟨n, hn, hne, sv, hk⟩ := isVal_mem hval
  obtain ⟨hnr', _, _, _⟩ := wf_parts hw'
  have hval' : st'.isVal x = true := by
    rw [← hne]
    exact isVal_of_node hnr' (hx.1 n hn) hk
  have hc' := h2 (hsrc.trans hty) x (by rw [hst]; exact hxn) hval'
  rw [← hne] at hc' ⊢
  rw [← content_sub v hw hw' hx.1 n hn]
  exact hc'

/-- A valuation that chooses among a larger state's joins chooses among those
of a state it extends. -/
theorem choosesIn_of_extends {P : SValuation → Prop} {st st' : State σ} (hx : State.ExtendsWhere P st st')
    {v : SValuation} (hP : P v) (h : v.choosesIn st') : v.choosesIn st := by
  intro e he hc
  obtain ⟨e', he', heq, hcond⟩ := hx.2.2 e he
  obtain ⟨i, hi, ht⟩ := h e' he' (hcond v hP hc)
  refine ⟨i, ?_, ?_⟩
  · rw [← heq]
    exact hi
  · rw [← heq]
    exact ht

/-- A contradictory state stays contradictory in every well-formed state that
extends it. -/
theorem contradictory_of_extends {st st' : State σ} (hw : st.WellFormed = true) (hw' : st'.WellFormed = true)
    (hx : st.Extends st') (h : Contradictory σ st) : Contradictory σ st' := by
  intro v entry now history hch hfacts
  exact h v entry now history (choosesIn_of_extends hx.1 trivial hch)
    (factsHold_of_extends hw hw' hx.1 trivial hfacts)

/-! ## A join's choice a state does not name -/

/-- A valuation with the input a join took changed. -/
def retookV (v : SValuation) (j : String) (k : Option Nat) : SValuation :=
  { v with took := fun x => if x == j then k else v.took x }

theorem took_retook (v : SValuation) {j x : String} (k : Option Nat) (h : (x == j) = false) :
    (retookV v j k).took x = v.took x := by
  show (if x == j then k else v.took x) = v.took x
  rw [h, ite_eq_right Bool.false_ne_true]

theorem holds_retook (v : SValuation) (j : String) (k : Option Nat) (c : Cond)
    (hc : condNamesJoin c j = false) : (retookV v j k).holds c = v.holds c := by
  unfold SValuation.holds
  apply listAll_congr c
  intro t ht
  have htj : (t.join == j) = false := by
    have h' := List.any_eq_false.1 hc t ht
    simpa using h'
  simp only [took_retook v k htj]

private theorem refOrigin_retook (v : SValuation) (j : String) (k : Option Nat)
    (s : RefSelection) (hs : s.namesJoin j = false) :
    s.origin (retookV v j k).took = s.origin v.took := by
  have same : ∀ (joins : List (String × RefJoin)) (start : Option String),
      joins.any (·.2.choice == j) = false →
      joins.foldl (RefJoin.follow (retookV v j k).took) start =
        joins.foldl (RefJoin.follow v.took) start := by
    intro joins
    induction joins with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro start h
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      have step : RefJoin.follow (retookV v j k).took start e = RefJoin.follow v.took start e := by
        simp only [RefJoin.follow, took_retook v k h.1]
      simp only [List.foldl_cons, step]
      exact ih _ h.2
  exact same s.joins (some s.root) hs

/-- What the definition of a node that does not name a join gives it is one
under two valuations that differ only in what that join took. -/
theorem nodeContent_retook (v : SValuation) (j : String) (k : Option Nat) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (n : SNode σ) (hn : n.namesJoin j = false) :
    nodeContent σ (retookV v j k) memo tyOf n = nodeContent σ v memo tyOf n := by
  obtain ⟨nm, kind, ty⟩ := n
  cases kind with
  | val sv =>
    cases sv with
    | guarded ts src =>
      have hc : activeChoice (retookV v j k) memo ts = activeChoice v memo ts := by
        apply activeChoice_congr
        intro t ht
        have h' := List.any_eq_false.1 hn t ht
        have hcond : condNamesJoin t.cond j = false := by simpa using h'
        simp only [RefTarget.selected, holds_retook v j k t.cond hcond]
      simp only [nodeContent, hc] <;> rfl
    | refRead reads selection =>
      change (selection.namesJoin j || reads.any fun r => condNamesJoin r.target.cond j) = false at hn
      obtain ⟨hroute, hreads⟩ := Bool.or_eq_false_iff.1 hn
      have hsource := refOrigin_retook v j k selection hroute
      have hs : reads.filter (RefRead.selected (selection.origin (retookV v j k).took) (retookV v j k) memo) =
          reads.filter (RefRead.selected (selection.origin v.took) v memo) := by
        apply List.filter_congr
        intro r hr
        have hc : condNamesJoin r.target.cond j = false := by
          simpa using List.any_eq_false.1 hreads r hr
        simp only [RefRead.selected, RefTarget.selected, hsource, holds_retook v j k r.target.cond hc]
      have hc : ∀ r : RefRead, r.content σ (retookV v j k) memo tyOf = r.content σ v memo tyOf := fun _ => rfl
      simp only [nodeContent, hs, hc]
    | ref ts =>
      have hf : ts.find? (RefTarget.selected (retookV v j k) memo) = ts.find? (RefTarget.selected v memo) := by
        apply listFind?_congr ts
        intro t ht
        have h' := List.any_eq_false.1 hn t ht
        have hc : condNamesJoin t.cond j = false := by simpa using h'
        simp only [RefTarget.selected, holds_retook v j k t.cond hc]
      have hg : ∀ t : RefTarget, t.given σ (retookV v j k) memo tyOf nm = t.given σ v memo tyOf nm := fun t =>
        given_congr t rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      simp only [nodeContent, hf, hg]
    | summary ts =>
      have hs : ∀ t ∈ ts, t.selected (retookV v j k) memo = t.selected v memo := by
        intro t ht
        have h' := List.any_eq_false.1 hn t ht
        have hc : condNamesJoin t.cond j = false := by simpa using h'
        simp only [RefTarget.selected, holds_retook v j k t.cond hc]
      have hf : ts.find? (RefTarget.selected (retookV v j k) memo) = ts.find? (RefTarget.selected v memo) :=
        listFind?_congr ts hs
      have ha : activeChoice (retookV v j k) memo ts = activeChoice v memo ts := activeChoice_congr ts hs
      have hg : ∀ t : RefTarget, t.given σ (retookV v j k) memo tyOf nm = t.given σ v memo tyOf nm := fun t =>
        given_congr t rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      simp only [nodeContent, hf, ha, hg] <;> rfl
    | handed call =>
      have h := tableGives_congr (σ := σ) (v := retookV v j k) (v' := v) (memo := memo) (memo' := memo) (tyOf := tyOf)
        (tyOf' := tyOf) call (fun _ _ => rfl) (fun _ _ => rfl)
        (fun t ht => holds_retook v j k t.target.cond (by simpa using List.any_eq_false.1 hn t ht)) (fun _ _ => rfl)
      simp only [nodeContent, h] <;> rfl
    | _ => rfl
  | ver vr =>
    cases vr with
    | cond c choice chosen other =>
      have hc : (retookV v j k).holds c = v.holds c := holds_retook v j k c hn
      simp only [nodeContent, hc]
    | joined j' ins =>
      have hj : (retookV v j k).took j' = v.took j' := took_retook v k hn
      simp only [nodeContent, hj]
    | stored old call i t =>
      obtain ⟨hn1, hn2⟩ := Bool.or_eq_false_iff.1 hn
      have h := tablePuts_congr (σ := σ) (v := retookV v j k) (v' := v) (memo := memo) (memo' := memo) (tyOf := tyOf)
        (tyOf' := tyOf) call i t (fun _ _ => rfl) (fun _ _ => rfl)
        (fun t ht => holds_retook v j k t.target.cond (by simpa using List.any_eq_false.1 hn2 t ht)) (fun _ _ => rfl)
        (fun _ _ => rfl) (holds_retook v j k t.target.cond hn1) rfl
      have hl := tableLacks_congr (σ := σ) (v := retookV v j k) (v' := v) (memo := memo) (memo' := memo) (tyOf := tyOf)
        (tyOf' := tyOf) call i t (fun _ _ => rfl) (fun _ _ => rfl)
        (fun t ht => holds_retook v j k t.target.cond (by simpa using List.any_eq_false.1 hn2 t ht)) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (holds_retook v j k t.target.cond hn1) rfl
      simp only [nodeContent, h, hl]
    | _ => rfl

/-- A node that does not name a join has one content under two valuations
that differ only in what that join took. -/
theorem evalNode_retook (v : SValuation) (j : String) (k : Option Nat) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (n : SNode σ) (hn : n.namesJoin j = false) :
    evalNode σ (retookV v j k) memo tyOf n = evalNode σ v memo tyOf n := by
  unfold evalNode
  rw [nodeContent_retook v j k memo tyOf n hn]

theorem foldMemo_retook (v : SValuation) (j : String) (k : Option Nat) (tyOf : String → Option σ.Ty) :
    ∀ (ns : List (SNode σ)), (∀ n ∈ ns, n.namesJoin j = false) →
      foldMemo σ (retookV v j k) tyOf ns = foldMemo σ v tyOf ns
  | [], _ => rfl
  | n :: ns, h => by
    have ih := foldMemo_retook v j k tyOf ns (fun m hm => h m (List.mem_cons_of_mem _ hm))
    rw [foldMemo_cons, foldMemo_cons, ih, evalNode_retook v j k _ tyOf n (h n List.mem_cons_self)]

/-- Preparing a batch changes no earlier own value, including the
private inputs of earlier effects and header overlays. -/
theorem supply_own (v : SValuation) {batch : List (String × Option Held)}
    {x : String} {h : Option Held} (hx : batch.lookup x = some h) :
    (v.supply batch).own x = h := by simp [SValuation.supply, hx]

theorem supply_base (v : SValuation) {batch : List (String × Option Held)}
    {x : String} {w : Owned} (hx : batch.lookup x = some (some (.owned w))) :
    (v.supply batch).base x = some w := by simp [SValuation.supply, hx]

/-- A fresh independent input takes its actual content. An older
version of the formal plays no part in this lookup. -/
theorem supplied_read (v : SValuation) {batch : List (String × Option Held)}
    {x : String} {h : Held} (hx : batch.lookup x = some (some h))
    (st : State σ) (memo : List (String × Option Held)) (ty : σ.Ty)
    (ht : inTypeRange σ h ty = true) :
    evalNode σ (v.supply batch) memo st.tyOf ⟨x, .val .own, ty⟩ = some h := by
  simp [evalNode, nodeContent, supply_own v hx, Option.filter, ht]

/-- A scoped family has one input for the capture. Every logical
offset and suffix in it reads the physical selection in the supplying
store, including failure at either step. -/
theorem supplied_projection (laws : StateLaws σ) (v : SValuation)
    {batch : List (String × Option Held)} {x : String} {s : Store} {es : List Place}
    (hx : batch.lookup x = some (some (.owned (projectRange s es))))
    (st : State σ) (memo : List (String × Option Held)) {ty el : σ.Ty}
    (he : σ.element ty = some el) (i : Nat) (rest : Path) :
    let n : SNode σ := ⟨x, .val .own, σ.projectionTy ty⟩
    let w := evalNode σ (v.supply batch) memo st.tyOf n
    (contentValue [(x, w)] x).bind (fun a => a.at? (i :: rest)) =
      es[i]?.bind (fun p => ownedAt s ⟨p.root, p.path ++ rest⟩) := by
  obtain ⟨_, hr, hv, _⟩ := laws.projection_slots ty el he
  have ht : inTypeRange σ (.owned (projectRange s es)) (σ.projectionTy ty) = true := by
    simp only [inTypeRange, hr, hv]
  dsimp only
  rw [supplied_read v hx st memo _ ht, contentValue, contentIn_cons_self]
  exact projectRange_at s es i rest

theorem evalNode_supply (v : SValuation) (batch : List (String × Option Held))
    (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) (n : SNode σ)
    (hn : batch.lookup n.name = none) :
    evalNode σ (v.supply batch) memo tyOf n = evalNode σ v memo tyOf n := by
  have hown : (v.supply batch).own n.name = v.own n.name := by simp [SValuation.supply, hn]
  have hbase : (v.supply batch).base n.name = v.base n.name := by simp [SValuation.supply, hn]
  have hg : ∀ t : RefTarget, t.given σ (v.supply batch) memo tyOf n.name = t.given σ v memo tyOf n.name := fun t =>
    given_congr t rfl hown (fun _ _ => rfl) (fun _ _ => rfl)
  unfold evalNode nodeContent
  rw [hown, hbase]
  simp only [hg] <;> rfl

theorem foldMemo_supply (v : SValuation) (batch : List (String × Option Held))
    (tyOf : String → Option σ.Ty) :
    ∀ ns : List (SNode σ), (∀ n ∈ ns, batch.lookup n.name = none) →
      foldMemo σ (v.supply batch) tyOf ns = foldMemo σ v tyOf ns
  | [], _ => rfl
  | n :: ns, h => by
    have ih := foldMemo_supply v batch tyOf ns fun m hm => h m (List.mem_cons_of_mem _ hm)
    rw [foldMemo_cons, foldMemo_cons, ih, evalNode_supply v batch _ tyOf n (h n List.mem_cons_self)]

theorem evalAll_supply (v : SValuation) (st : State σ) (batch : List (String × Option Held))
    (h : ∀ n ∈ st.nodes, batch.lookup n.name = none) :
    evalAll σ (v.supply batch) st = evalAll σ v st :=
  foldMemo_supply v batch st.tyOf st.nodes h

theorem coversUnder_supply {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (batch : List (String × Option Held)) (hfresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
    (h : CoversUnder σ st a v) : CoversUnder σ st a (v.supply batch) := by
  obtain ⟨ht, hp, hc, hr, hf⟩ := h
  have he := evalAll_supply v st batch hfresh
  refine ⟨ht, hp, hc, ?_, ?_⟩
  · rw [he]
    exact hr
  · intro fact hm ha
    rw [he]
    exact hf fact hm ha

/-- Fresh raw inputs do not change the frame of the state that
supplies them. The lookup used to prepare the batch can thus also
be used after it is installed. -/
theorem pointFrame_supply (v : SValuation) (st : State σ) (a : ArrivalAt σ)
    (batch : List (String × Option Held)) (hfresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) :
    pointFrame σ st (v.supply batch) a = pointFrame σ st v a := by
  have he : pointEntry σ st (v.supply batch) = pointEntry σ st v := by
    funext x
    simp only [pointEntry, evalAll_supply v st batch hfresh] <;> rfl
  simp only [pointFrame, he]

/-- Prepare independent observations in the source frame. The new
valuation preserves coverage, and every input lookup comes from the
same frame even after the change of valuation. -/
theorem prepare_inputs {st : State σ} {a : ArrivalAt σ} {v : SValuation} (m : ReadMap)
    (h : CoversUnder σ st a v)
    (hfresh : ∀ n ∈ st.nodes, (m.batch σ (pointFrame σ st v a)).lookup n.name = none) :
    let w := v.supply (m.batch σ (pointFrame σ st v a))
    CoversUnder σ st a w ∧ ∀ x y, (m.batch σ (pointFrame σ st w a)).lookup x = some y →
      w.own x = y := by
  dsimp only
  refine ⟨coversUnder_supply _ hfresh h, ?_⟩
  rw [pointFrame_supply v st a _ hfresh]
  exact fun _ _ hx => supply_own v hx

/-- A constant brought in by the other arm has no effect on the
evaluation of any node of the input that was taken. -/
theorem evalAll_prepareConstants (v : SValuation) (st : State σ) (a : ArrivalAt σ) :
    evalAll σ (v.prepareConstants st a) st = evalAll σ v st := by
  have step (memo : List (String × Option Held)) (n : SNode σ) (hn : n ∈ st.nodes) :
      evalNode σ (v.prepareConstants st a) memo st.tyOf n = evalNode σ v memo st.tyOf n := by
    have known : st.has n.name = true := by
      unfold State.has State.node?
      cases hf : st.nodes.find? (·.name == n.name) with
      | none =>
        have hno := List.find?_eq_none.1 hf n hn
        simp at hno
      | some m => rfl
    have hb : (v.prepareConstants st a).base n.name = v.base n.name := by
      simp [SValuation.prepareConstants, known]
    have hg : ∀ t : RefTarget, t.given σ (v.prepareConstants st a) memo st.tyOf n.name =
        t.given σ v memo st.tyOf n.name := fun t => given_congr t rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    unfold evalNode nodeContent
    rw [hb]
    simp only [hg] <;> rfl
  suffices ∀ ns : List (SNode σ), (∀ n ∈ ns, n ∈ st.nodes) →
      foldMemo σ (v.prepareConstants st a) st.tyOf ns = foldMemo σ v st.tyOf ns from
    this st.nodes (fun _ h => h)
  intro ns
  induction ns with
  | nil => intro; rfl
  | cons n ns ih =>
    intro sub
    rw [foldMemo_cons, foldMemo_cons, ih (fun m h => sub m (List.mem_cons_of_mem _ h)),
      step _ n (sub n List.mem_cons_self)]

theorem coversUnder_prepareConstants {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (h : CoversUnder σ st a v) : CoversUnder σ st a (v.prepareConstants st a) := by
  obtain ⟨ht, hp, hc, hr, hf⟩ := h
  refine ⟨ht, hp, hc, ?_, ?_⟩
  · rw [evalAll_prepareConstants]
    exact hr
  · intro fact hm ha
    rw [evalAll_prepareConstants]
    exact hf fact hm ha

/-- The parts of a state's not naming a join. -/
theorem namesJoin_parts {st : State σ} {j : String} (h : st.namesJoin j = false) :
    (∀ e ∈ st.joins, (e.2.1 == j) = false ∧ condNamesJoin e.1 j = false) ∧
      (∀ f ∈ st.facts, condNamesJoin f.cond j = false) ∧ (∀ n ∈ st.nodes, n.namesJoin j = false) := by
  simp only [State.namesJoin, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A state that does not name a join covers an arrival under a valuation
exactly where it covers an arrival that differs from it only in what that
join took, under the valuation with that choice. -/
theorem coversUnder_retook {st : State σ} {a a' : ArrivalAt σ} {v : SValuation} (j : String)
    (hj : st.namesJoin j = false) (hs : a'.store = a.store) (he : a'.entry = a.entry)
    (hh : a'.history = a.history) (hp : a'.place = a.place) (ht : ∀ x, x ≠ j → a'.took x = a.took x)
    (h : CoversUnder σ st a v) : CoversUnder σ st a' (retookV v j (a'.took j)) := by
  obtain ⟨hjn, hfn, hnn⟩ := namesJoin_parts hj
  obtain ⟨htook, hplace, hch, hroots, hfacts⟩ := h
  have hev : evalAll σ (retookV v j (a'.took j)) st = evalAll σ v st :=
    foldMemo_retook v j (a'.took j) st.tyOf st.nodes hnn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext x
    show (if x == j then a'.took j else v.took x) = a'.took x
    cases hx : x == j
    · rw [ite_eq_right Bool.false_ne_true, htook, ht x (by simpa using hx)]
    · rw [ite_eq_left rfl, beq_iff_eq.1 hx]
  · show v.place = a'.place
    rw [hplace, hp]
  · intro e hem hc
    rw [holds_retook v j _ e.1 (hjn e hem).2] at hc
    obtain ⟨i, hi, hti⟩ := hch e hem hc
    exact ⟨i, hi, by rw [took_retook v _ (hjn e hem).1]; exact hti⟩
  · intro r hr
    obtain ⟨p, hpa, hroot⟩ := hroots r hr
    refine ⟨p, by rw [hp]; exact hpa, ?_⟩
    rw [he, hs, hev]
    exact hroot
  · rw [he, hs, hh]
    intro fact hf hc
    rw [holds_retook v j _ fact.cond (hfn fact hf)] at hc
    rw [hev]
    exact hfacts fact hf hc

/-- A state that does not name a join covers an arrival exactly where it
covers an arrival that differs from it only in what that join took. -/
theorem covers_retook {st : State σ} {a a' : ArrivalAt σ} (j : String) (hj : st.namesJoin j = false)
    (hs : a'.store = a.store) (he : a'.entry = a.entry) (hh : a'.history = a.history)
    (hp : a'.place = a.place) (ht : ∀ x, x ≠ j → a'.took x = a.took x) :
    Covers σ st a ↔ Covers σ st a' :=
  ⟨fun ⟨_, hv⟩ => ⟨_, coversUnder_retook j hj hs he hh hp ht hv⟩,
   fun ⟨_, hv⟩ => ⟨_, coversUnder_retook j hj hs.symm he.symm hh.symm hp.symm
     (fun x hx => (ht x hx).symm) hv⟩⟩

/-! ## The small transfers -/

theorem setRoot_nodes (st : State σ) (r ver : String) : (st.setRoot r ver).nodes = st.nodes := rfl

theorem setRoot_facts (st : State σ) (r ver : String) : (st.setRoot r ver).facts = st.facts := rfl

theorem setRoot_joins (st : State σ) (r ver : String) : (st.setRoot r ver).joins = st.joins := rfl

theorem setRoot_node? (st : State σ) (r ver x : String) : (st.setRoot r ver).node? x = st.node? x := rfl

theorem setRoot_tyOf (st : State σ) (r ver x : String) : (st.setRoot r ver).tyOf x = st.tyOf x := rfl

theorem setRoot_canon (st : State σ) (r ver x : String) : (st.setRoot r ver).canon x = st.canon x := rfl

theorem setRoot_rootVer_self (st : State σ) (r ver : String) : (st.setRoot r ver).rootVer r = some ver := by
  show (((r, ver) :: st.roots.filter (·.1 != r)).lookup r) = some ver
  simp

/-- A lookup at a key a filter keeps is the lookup in the whole list. -/
theorem lookup_filter_ne {β : Type} (r x : String) (hx : x ≠ r) :
    ∀ (l : List (String × β)), (l.filter (·.1 != r)).lookup x = l.lookup x
  | [] => rfl
  | (k, b) :: l => by
    have ih := lookup_filter_ne r x hx l
    by_cases hk : k = r
    · have e : ((k, b) :: l).filter (·.1 != r) = l.filter (·.1 != r) := by
        simp [hk]
      rw [e, ih, List.lookup_cons]
      cases hb : x == k
      · rfl
      · exact absurd ((beq_iff_eq.1 hb).trans hk) hx
    · have e : ((k, b) :: l).filter (·.1 != r) = (k, b) :: l.filter (·.1 != r) := by
        simp [hk]
      rw [e, List.lookup_cons, List.lookup_cons, ih]

theorem setRoot_rootVer_ne (st : State σ) {r r' : String} (ver : String) (h : r' ≠ r) :
    (st.setRoot r ver).rootVer r' = st.rootVer r' := by
  have hb : (r' == r) = false := by simpa using h
  show (((r, ver) :: st.roots.filter (·.1 != r)).lookup r') = st.roots.lookup r'
  rw [List.lookup_cons, hb]
  exact lookup_filter_ne r r' h st.roots

theorem addFact_nodes_eq (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : (st.addFact id c s src route).nodes = st.nodes := by
  unfold State.addFact
  split <;> rfl

theorem addFact_nodes (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).nodes = st.nodes :=
  addFact_nodes_eq st id c s src none

theorem addFact_roots (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).roots = st.roots := by
  unfold State.addFact
  split <;> rfl

theorem addFact_aliases (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).aliases = st.aliases := by
  unfold State.addFact
  split <;> rfl

theorem addFact_joins (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).joins = st.joins := by
  unfold State.addFact
  split <;> rfl

theorem addFact_node? (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (x : String) :
    (st.addFact id c s src).node? x = st.node? x := by
  unfold State.node?
  rw [addFact_nodes]

theorem addFact_tyOf (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (x : String) :
    (st.addFact id c s src).tyOf x = st.tyOf x := by
  unfold State.tyOf
  rw [addFact_node?]

theorem addFact_rootVer (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (r : String) :
    (st.addFact id c s src).rootVer r = st.rootVer r := by
  unfold State.rootVer
  rw [addFact_roots]

theorem addFact_canon (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) (x : String) :
    (st.addFact id c s src).canon x = st.canon x := by
  unfold State.canon
  rw [addFact_aliases]

/-- A fact is kept by adding another. -/
theorem addFact_keeps (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    ∀ f ∈ st.facts, f ∈ (st.addFact id c s src).facts := by
  intro f hf
  unfold State.addFact
  split
  · exact hf
  · exact List.mem_append_left _ hf

/-- A fact of a name the state has none of is added. -/
theorem addFact_facts_new (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (h : st.facts.any (·.id == id) = false) :
    (st.addFact id c s src).facts = st.facts ++ [{ id, cond := c, stated := s, source := src }] := by
  simp [State.addFact, h]

theorem addNode_of_has (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : st.has name = true) :
    st.addNode name k ty = st := by
  simp [State.addNode, h]

theorem addNode_nodes (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : st.has name = false) :
    (st.addNode name k ty).nodes = { name, kind := k, ty } :: st.nodes := by
  simp [State.addNode, h]

theorem addNode_keeps (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    ∀ n ∈ st.nodes, n ∈ (st.addNode name k ty).nodes := by
  intro n hn
  unfold State.addNode
  split
  · exact hn
  · exact List.mem_cons_of_mem _ hn

theorem addNode_facts (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).facts = st.facts := by
  unfold State.addNode
  split <;> rfl

theorem addNode_roots (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).roots = st.roots := by
  unfold State.addNode
  split <;> rfl

theorem addNode_aliases (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).aliases = st.aliases := by
  unfold State.addNode
  split <;> rfl

theorem addNode_joins (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (st.addNode name k ty).joins = st.joins := by
  unfold State.addNode
  split <;> rfl

theorem addNode_canon (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (x : String) :
    (st.addNode name k ty).canon x = st.canon x := by
  unfold State.canon
  rw [addNode_aliases]

theorem addNode_rootVer (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (r : String) :
    (st.addNode name k ty).rootVer r = st.rootVer r := by
  unfold State.rootVer
  rw [addNode_roots]

theorem addNode_node?_ne (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) {x : String}
    (hx : x ≠ name) : (st.addNode name k ty).node? x = st.node? x := by
  unfold State.addNode
  split
  · rfl
  · have hb : (name == x) = false := by simpa using hx.symm
    unfold State.node?
    simp only [List.find?_cons, hb]

theorem addNode_node?_self (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) (h : st.has name = false) :
    (st.addNode name k ty).node? name = some { name, kind := k, ty } := by
  unfold State.node?
  rw [addNode_nodes st name k ty h]
  simp

theorem addNode_tyOf_ne (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) {x : String}
    (hx : x ≠ name) : (st.addNode name k ty).tyOf x = st.tyOf x := by
  unfold State.tyOf
  rw [addNode_node?_ne st name k ty hx]

/-- A fold that keeps a part of a state keeps it. -/
theorem foldl_preserves {α β : Type} (P : State σ → β) {g : State σ → α → State σ}
    (hg : ∀ st a, P (g st a) = P st) : ∀ (l : List α) (st : State σ), P (l.foldl g st) = P st
  | [], _ => rfl
  | a :: l, st => by rw [List.foldl_cons, foldl_preserves P hg l (g st a), hg]

/-- A fold of `addFact` keeps each fact. -/
theorem foldl_addFact_keeps {α : Type} {g : State σ → α → State σ}
    (hg : ∀ st a, ∀ f ∈ st.facts, f ∈ (g st a).facts) :
    ∀ (l : List α) (st : State σ), ∀ f ∈ st.facts, f ∈ (l.foldl g st).facts
  | [], _, _, hf => hf
  | a :: l, st, f, hf => by
    rw [List.foldl_cons]
    exact foldl_addFact_keeps hg l (g st a) f (hg st a f hf)

theorem addValue_roots (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) :
    (st.addValue name v ty).roots = st.roots := by
  simp only [State.addValue, State.addTypeFacts]
  split
  · rfl
  · rw [foldl_preserves State.roots, addNode_roots]
    intro st' a
    obtain ⟨s, i⟩ := a
    exact addFact_roots _ _ _ _ _

theorem addValue_aliases (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) :
    (st.addValue name v ty).aliases = st.aliases := by
  simp only [State.addValue, State.addTypeFacts]
  split
  · rfl
  · rw [foldl_preserves State.aliases, addNode_aliases]
    intro st' a
    obtain ⟨s, i⟩ := a
    exact addFact_aliases _ _ _ _ _

theorem addValue_nodes (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) :
    (st.addValue name v ty).nodes = (st.addNode name (.val v) ty).nodes := by
  simp only [State.addValue, State.addTypeFacts]
  split
  · rename_i h
    rw [addNode_of_has st name _ ty h]
  · rw [foldl_preserves State.nodes]
    intro st' a
    obtain ⟨s, i⟩ := a
    exact addFact_nodes _ _ _ _ _

theorem addValue_canon (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) (x : String) :
    (st.addValue name v ty).canon x = st.canon x := by
  unfold State.canon
  rw [addValue_aliases]

theorem addValue_rootVer (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) (r : String) :
    (st.addValue name v ty).rootVer r = st.rootVer r := by
  unfold State.rootVer
  rw [addValue_roots]

theorem addValue_node?_ne (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) {x : String}
    (hx : x ≠ name) : (st.addValue name v ty).node? x = st.node? x := by
  unfold State.node?
  rw [addValue_nodes]
  exact addNode_node?_ne st name _ ty hx

theorem addValue_keeps (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) :
    (∀ n ∈ st.nodes, n ∈ (st.addValue name v ty).nodes) ∧
      ∀ f ∈ st.facts, f ∈ (st.addValue name v ty).facts := by
  refine ⟨fun n hn => by rw [addValue_nodes]; exact addNode_keeps st name _ ty n hn, fun f hf => ?_⟩
  simp only [State.addValue, State.addTypeFacts]
  split
  · exact hf
  · apply foldl_addFact_keeps
    · intro st' a
      obtain ⟨s, i⟩ := a
      exact addFact_keeps _ _ _ _ _
    · rw [addNode_facts]
      exact hf

theorem alias_nodes (st : State σ) (name x : String) : (st.alias name x).nodes = st.nodes := by
  unfold State.alias
  split <;> rfl

theorem alias_facts (st : State σ) (name x : String) : (st.alias name x).facts = st.facts := by
  unfold State.alias
  split <;> rfl

theorem alias_roots (st : State σ) (name x : String) : (st.alias name x).roots = st.roots := by
  unfold State.alias
  split <;> rfl

theorem alias_node? (st : State σ) (name x y : String) : (st.alias name x).node? y = st.node? y := by
  unfold State.node?
  rw [alias_nodes]

theorem alias_tyOf (st : State σ) (name x y : String) : (st.alias name x).tyOf y = st.tyOf y := by
  unfold State.tyOf
  rw [alias_node?]

theorem alias_rootVer (st : State σ) (name x r : String) : (st.alias name x).rootVer r = st.rootVer r := by
  unfold State.rootVer
  rw [alias_roots]

theorem alias_canon_ne (st : State σ) (name x : String) {y : String} (hy : y ≠ name) :
    (st.alias name x).canon y = st.canon y := by
  unfold State.alias
  split
  · rfl
  · have hb : (y == name) = false := by simpa using hy
    simp only [State.canon, List.lookup_cons, hb]

/-! ## A value's type range -/

/-- What `Option.filter` keeps meets the test. -/
theorem filter_some_prop {α : Type} {p : α → Bool} : ∀ {o : Option α} {a : α}, o.filter p = some a → p a = true
  | none, _, h => by simp [Option.filter] at h
  | some b, a, h => by
    cases hp : p b with
    | false => simp [Option.filter, hp] at h
    | true =>
      have hb : b = a := by simpa [Option.filter, hp] using h
      rw [← hb]
      exact hp

/-- A value node's content is what its definition gives it, where that lies
in its type's range. -/
theorem evalNode_val {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {n : SNode σ} {sv : SVal} (hk : n.kind = .val sv) :
    evalNode σ v memo tyOf n = Option.filter (fun h => inTypeRange σ h n.ty) (nodeContent σ v memo tyOf n) := by
  obtain ⟨nm, kind, ty⟩ := n
  cases hk
  rfl

/-- Under `StateLaws.ranges` and `StateLaws.variants`, a value of a type lies
in its range, so the filter of `evalNode` keeps each content `NewNodesTaken`
and `StoreTyped` speak of. -/
theorem inTypeRange_of_typed (hl : StateLaws σ) {w : Owned} {ty : σ.Ty} (h : σ.typed w ty = true) :
    inTypeRange σ (.owned w) ty = true := by
  unfold inTypeRange
  cases hr : σ.range ty with
  | some p =>
    obtain ⟨lo, hi⟩ := p
    obtain ⟨b, s, z, hw, hlo, hhi⟩ := hl.ranges w ty lo hi h hr
    subst hw
    simp [hlo, hhi]
  | none =>
    cases hv : σ.variants ty with
    | none => rfl
    | some vs =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        obtain ⟨hp, t, ps, hw, ht⟩ := hl.variants w ty (v :: vs) h hv
        subst hw
        simpa using ht

/-- A content `typedHeld` of a type lies in its range. -/
theorem inTypeRange_of_typedHeld {h : Held} {ty : σ.Ty} (ht : typedHeld σ h ty = true) :
    inTypeRange σ h ty = true := by
  unfold typedHeld at ht
  rw [Bool.and_eq_true] at ht
  exact ht.1

/-- Under `StateLaws.range_ordered`, the content `defaultHeld` binds a value
to lies in the value's type's range. -/
theorem defaultHeld_inRange (hl : StateLaws σ) {ty : σ.Ty} {h : Held} (hd : defaultHeld σ ty = some h) :
    inTypeRange σ h ty = true := by
  unfold defaultHeld at hd
  unfold inTypeRange
  cases hr : σ.range ty with
  | some p =>
    obtain ⟨lo, hi⟩ := p
    rw [hr] at hd
    have hh : h = .owned (.int 128 true lo) := by simpa using hd.symm
    subst hh
    have hle := hl.range_ordered ty lo hi hr
    simp [hle]
  | none =>
    rw [hr] at hd
    cases hv : σ.variants ty with
    | none => rw [hv] at hd
    | some vs =>
      rw [hv] at hd
      cases vs with
      | nil => simp at hd
      | cons v vs =>
        have hh : h = .owned (.agg false 0 .nil) := by simpa using hd.symm
        subst hh
        simp

/-- A type with no default content has no type fact. -/
theorem typeFacts_nil_of_default {ty : σ.Ty} (hd : defaultHeld σ ty = none) (x : String) (s : Stated)
    (hs : s ∈ typeFacts σ x ty) : False := by
  unfold defaultHeld at hd
  unfold typeFacts at hs
  cases hr : σ.range ty with
  | some p =>
    obtain ⟨lo, hi⟩ := p
    rw [hr] at hd
    simp at hd
  | none =>
    rw [hr] at hd hs
    cases hv : σ.variants ty with
    | none => rw [hv] at hs; simp at hs
    | some vs =>
      rw [hv] at hd hs
      cases vs with
      | nil => simp at hs
      | cons v vs => simp at hd

/-- The index of an element of a list with no element twice is its place. -/
theorem indexIn_getElem : ∀ (L : List String), L.Nodup → ∀ (t : Nat) (ht : t < L.length), indexIn L[t] L = some t
  | [], _, t, ht => by simp at ht
  | y :: ys, hnd, t, ht => by
    cases t with
    | zero => simp [indexIn]
    | succ k =>
      have hk : k < ys.length := by simpa using ht
      have hy : y ∉ ys := (List.nodup_cons.1 hnd).1
      have hmem : ys[k] ∈ ys := by
        first
          | exact List.getElem_mem hk
          | exact List.getElem_mem ..
          | simp
      have hne : (y == ys[k]) = false := by
        have h' : y ≠ ys[k] := fun h => hy (h ▸ hmem)
        simpa using h'
      have ih := indexIn_getElem ys (List.nodup_cons.1 hnd).2 k hk
      simp [indexIn, hne, ih]

/-- A name of a list has an index in it. -/
theorem indexIn_of_mem : ∀ (L : List String) (w : String), w ∈ L → ∃ k, indexIn w L = some k
  | [], w, h => by cases h
  | y :: ys, w, h => by
    cases hb : y == w with
    | true => exact ⟨0, by simp [indexIn, hb]⟩
    | false =>
      have hw : w ∈ ys := by
        rcases List.mem_cons.1 h with h | h
        · subst h
          simp at hb
        · exact h
      obtain ⟨k, hk⟩ := indexIn_of_mem ys w hw
      exact ⟨k + 1, by simp [indexIn, hb, hk]⟩

/-- A variant atom over a name whose root holds an aggregate compares its tag
with the variant's index. -/
theorem evalRel_isV {f : RelFrame σ.toRelSetting} {x : String} {e : RootEntry σ.toRelSetting}
    (hb : List.lookup x f.bound = none) (he : f.lookup x = some e) {L : List String}
    (hv : σ.variants e.ty = some L) {hp : Bool} {t : Nat} {ps : Parts} (hh : e.held = .owned (.agg hp t ps))
    {w : String} {k : Nat} (hk : indexIn w L = some k) :
    evalRel σ.toRelSetting f (.isV (.name x) false w) = some (t == k) := by
  simp [evalRel, variantOperand, holdsVariant, Term.isRow, readAt, hb, he, hv, hh, Cursor.value?, Owned.tag?, hk]

/-- The truth value of a disjunction folded over atoms that each have one:
it holds where the first relation or an atom does. -/
theorem evalRel_foldl_bor {f : RelFrame σ.toRelSetting} (atom : String → Rel) :
    ∀ (ws : List String) (r : Rel) (b : Bool), evalRel σ.toRelSetting f r = some b →
      (∀ w ∈ ws, ∃ c, evalRel σ.toRelSetting f (atom w) = some c) →
      ∃ c, evalRel σ.toRelSetting f (ws.foldl (fun r w => .truth2 .bor r (atom w)) r) = some c ∧
        (b = true → c = true) ∧ (∀ w ∈ ws, evalRel σ.toRelSetting f (atom w) = some true → c = true)
  | [], r, b, hr, _ => ⟨b, hr, id, fun _ hw => by cases hw⟩
  | w :: ws, r, b, hr, hall => by
    obtain ⟨c0, hc0⟩ := hall w List.mem_cons_self
    have hstep : evalRel σ.toRelSetting f (.truth2 .bor r (atom w)) = some (b || c0) := by
      simp [evalRel, hr, hc0]
    obtain ⟨c, hc, hb, hws⟩ := evalRel_foldl_bor atom ws _ (b || c0) hstep
      (fun w' hw' => hall w' (List.mem_cons_of_mem _ hw'))
    refine ⟨c, hc, fun hbt => hb (by simp [hbt]), ?_⟩
    intro w' hw' ht
    rcases List.mem_cons.1 hw' with he | hw''
    · rw [he, hc0] at ht
      cases ht
      exact hb (by simp)
    · exact hws w' hw'' ht

/-- Each clause of a type's facts holds of a root that holds a content in
the type's range, where the variants of the type are distinct. -/
theorem typeFacts_of_inTypeRange (hl : StateLaws σ) {f : RelFrame σ.toRelSetting} {x : String}
    {e : RootEntry σ.toRelSetting} (hb : List.lookup x f.bound = none) (he : f.lookup x = some e)
    (hr : inTypeRange σ e.held e.ty = true) : ∀ s ∈ typeFacts σ x e.ty, Holds σ.toRelSetting f s := by
  intro s hs
  unfold typeFacts at hs
  unfold inTypeRange at hr
  cases hrange : σ.range e.ty with
  | some p =>
    obtain ⟨lo, hi⟩ := p
    rw [hrange] at hs hr
    obtain ⟨b, sg, z, hh, hlo, hhi⟩ : ∃ b sg z, e.held = .owned (.int b sg z) ∧ lo ≤ z ∧ z ≤ hi := by
      cases hh : e.held with
      | owned w =>
        cases w with
        | int b sg z =>
          rw [hh] at hr
          simp at hr
          exact ⟨b, sg, z, rfl, hr.1, hr.2⟩
        | _ => rw [hh] at hr; simp at hr
      | _ => rw [hh] at hr; simp at hr
    simp at hs
    rcases hs with hs | hs <;> subst hs
    · show evalRel σ.toRelSetting f (.cmp .le (.lit 128 true lo) (.name x)) = some true
      simp [evalRel, evalVal, hb, he, hh, Val.ofOwned, Cmp.eval, hlo]
    · show evalRel σ.toRelSetting f (.cmp .le (.name x) (.lit 128 true hi)) = some true
      simp [evalRel, evalVal, hb, he, hh, Val.ofOwned, Cmp.eval, hhi]
  | none =>
    rw [hrange] at hs hr
    cases hvs : σ.variants e.ty with
    | none => rw [hvs] at hs; simp at hs
    | some L =>
      rw [hvs] at hs hr
      cases L with
      | nil => simp at hs
      | cons v vs =>
        obtain ⟨hp, t, ps, hh, ht⟩ : ∃ hp t ps, e.held = .owned (.agg hp t ps) ∧ t < vs.length + 1 := by
          cases hh : e.held with
          | owned w =>
            cases w with
            | agg hp t ps =>
              rw [hh] at hr
              simp at hr
              exact ⟨hp, t, ps, rfl, hr⟩
            | _ => rw [hh] at hr; simp at hr
          | _ => rw [hh] at hr; simp at hr
        simp at hs
        subst hs
        show evalRel σ.toRelSetting f _ = some true
        have hnd := hl.variants_distinct e.ty (v :: vs) hvs
        have hatom : ∀ w ∈ (v :: vs), ∃ c, evalRel σ.toRelSetting f (.isV (.name x) false w) = some c := by
          intro w hw
          obtain ⟨k, hk⟩ := indexIn_of_mem (v :: vs) w hw
          exact ⟨_, evalRel_isV hb he hvs hh hk⟩
        obtain ⟨c0, hc0⟩ := hatom v List.mem_cons_self
        obtain ⟨c, hc, hb0, hws⟩ := evalRel_foldl_bor (fun w => Rel.isV (.name x) false w) vs _ c0 hc0
          (fun w hw => hatom w (List.mem_cons_of_mem _ hw))
        have ht' : t < (v :: vs).length := by simpa using ht
        have hk := indexIn_getElem (v :: vs) hnd t ht'
        have htrue : evalRel σ.toRelSetting f (.isV (.name x) false (v :: vs)[t]) = some true := by
          rw [evalRel_isV hb he hvs hh hk]
          simp
        have hmem : (v :: vs)[t] ∈ v :: vs := by
          first
            | exact List.getElem_mem ht'
            | exact List.getElem_mem ..
            | simp
        have hct : c = true := by
          rcases List.mem_cons.1 hmem with heq | hin
          · rw [heq, hc0] at htrue
            cases htrue
            exact hb0 rfl
          · exact hws _ hin htrue
        rw [hct] at hc
        exact hc

-- spec STATE-1 59f4085a10290ab4
/-- STATE-1's "each value lies in its type's range": in the frame of a
well-formed state's values every clause of the type facts of each value node
holds, under `StateLaws.range_ordered` and
`StateLaws.variants_distinct`: its content lies in its type's range
(`evalNode`), and a value with none is bound to the least value of the range
or the first variant (`frameEntry`). -/
theorem typeFacts_hold (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) (v : SValuation)
    (entry now : Store) (history : σ.History) {n : SNode σ} (hn : n ∈ st.nodes) {sv : SVal}
    (hk : n.kind = .val sv) :
    ∀ s ∈ typeFacts σ n.name n.ty, Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) s := by
  obtain ⟨hnr, hro, _, _⟩ := wf_parts hw
  have hlook : (frameOf σ st (evalAll σ v st) entry now history).lookup n.name =
      frameEntry σ (evalAll σ v st) n := by
    rw [frame_lookup _ _ _ _ hnr, node?_of_mem hnr hn]
    rfl
  cases hfh : frameHeld σ (evalAll σ v st) n with
  | none =>
    intro s hs
    exfalso
    have hd : defaultHeld σ n.ty = none := by
      unfold frameHeld at hfh
      cases hc : contentIn (evalAll σ v st) n.name with
      | none => rw [hc] at hfh; exact hfh
      | some h => rw [hc] at hfh; cases hfh
    exact typeFacts_nil_of_default hd n.name s hs
  | some h =>
    have hr : inTypeRange σ h n.ty = true := by
      unfold frameHeld at hfh
      cases hc : contentIn (evalAll σ v st) n.name with
      | none =>
        rw [hc] at hfh
        exact defaultHeld_inRange hl (ty := n.ty) hfh
      | some h' =>
        rw [hc] at hfh
        have hh : h' = h := by simpa using hfh
        subst hh
        have hev : contentIn (evalAll σ v st) n.name = evalNode σ v (evalAll σ v st) st.tyOf n :=
          fold_content v st.tyOf st.nodes hnr hro n hn
        rw [hev, evalNode_val hk] at hc
        exact filter_some_prop (p := fun h => inTypeRange σ h n.ty) hc
    have he : (frameOf σ st (evalAll σ v st) entry now history).lookup n.name =
        some { name := n.name, root := .binding ([], 0) n.name, held := h, ty := n.ty } := by
      rw [hlook]
      obtain ⟨nm, kind, ty⟩ := n
      cases hk
      unfold frameEntry
      rw [hfh]
      rfl
    exact typeFacts_of_inTypeRange hl (by rfl) he hr

/-! ## Reads that hold values -/

/-- A name a point frame gives a root is one `pointEntry` gives it. -/
theorem pointFrame_lookup_some {st : State σ} {v : SValuation} {a : ArrivalAt σ} {x : String}
    {e : RootEntry σ.toRelSetting} (h : (pointFrame σ st v a).lookup x = some e) :
    pointEntry σ st v x = some e := by
  unfold RelFrame.lookup at h
  have hm := List.mem_of_find?_eq_some h
  have hn : e.name = x := by simpa using List.find?_some h
  have he' : e ∈ st.names.filterMap (fun p => pointEntry σ st v p.1) := hm
  obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 he'
  obtain ⟨hqn, _⟩ := pointEntry_spec hq
  rw [← hn, hqn]
  exact hq

/-- A name `pointEntry` gives no root has none in the point frame. -/
theorem pointFrame_lookup_none {st : State σ} {v : SValuation} {a : ArrivalAt σ} {x : String}
    (h : pointEntry σ st v x = none) : (pointFrame σ st v a).lookup x = none := by
  cases hf : (pointFrame σ st v a).lookup x with
  | none => rfl
  | some e =>
    rw [pointFrame_lookup_some hf] at h
    cases h

/-- A name in scope `pointEntry` gives a root has it in the point frame. -/
theorem pointFrame_lookup_of {st : State σ} {v : SValuation} {a : ArrivalAt σ} {x r : String}
    {e : RootEntry σ.toRelSetting} (hl : st.names.lookup x = some r) (hpe : pointEntry σ st v x = some e) :
    (pointFrame σ st v a).lookup x = some e := by
  have hmem : e ∈ (pointFrame σ st v a).roots := by
    show e ∈ st.names.filterMap (fun p => pointEntry σ st v p.1)
    exact List.mem_filterMap.2 ⟨(x, r), mem_of_lookup _ hl, hpe⟩
  cases hf : (pointFrame σ st v a).lookup x with
  | none =>
    unfold RelFrame.lookup at hf
    have hno := List.find?_eq_none.1 hf e hmem
    have hen : e.name = x := (pointEntry_spec hpe).1
    simp [hen] at hno
  | some e' =>
    rw [pointFrame_lookup_some hf] at hpe
    exact hpe

/-- A read `valueReads` makes of one name of a list it makes of the list. -/
theorem valueReads_of_mem {st : State σ} {xs : List String} {x : String} (hx : x ∈ xs) {t : Term}
    (ht : t ∈ st.valueReads [x]) : t ∈ st.valueReads xs := by
  unfold State.valueReads at ht ⊢
  obtain ⟨y, hy, hty⟩ := List.mem_flatMap.1 ht
  have hyx : y = x := List.mem_singleton.1 hy
  subst hyx
  exact List.mem_flatMap.2 ⟨y, hx, hty⟩

theorem constant_none_of_bindingsApart {st : State σ} {xs : List String}
    (h : st.bindingsApart xs = true) (x : String) (hx : Term.name x ∈ st.valueReads xs) :
    σ.constant x = none := by
  unfold State.bindingsApart at h
  have hc : (σ.constant x).isNone = true := List.all_eq_true.mp h _ hx
  simpa using hc

/-- Under a covering valuation, if every read in `valueReads` succeeds in
the point frame then the corresponding places hold contents. Only the
bindings that `valueReads` reads must be distinct from constants. Otherwise
the frame could read a constant in place of a consumed binding. -/
theorem heldAt_of_readsHeld {st : State σ} {a : ArrivalAt σ} {v : SValuation} {xs : List String}
    (hc : CoversUnder σ st a v) (hk : ∀ x, Term.name x ∈ st.valueReads xs → σ.constant x = none)
    (h : frameReads σ (pointFrame σ st v a) (st.valueReads xs) = true) : HeldAt σ st a xs := by
  obtain ⟨_, hplace, _, hroots, _⟩ := hc
  have hbound : (pointFrame σ st v a).bound = [] := rfl
  have hall : ∀ t ∈ st.valueReads xs, readHolds σ.toRelSetting (pointFrame σ st v a) t = true :=
    List.all_eq_true.1 h
  unfold HeldAt heldAt
  rw [List.all_eq_true]
  intro x hx
  cases hl : st.names.lookup x with
  | none => simp
  | some r =>
    cases hv : st.rootVer r with
    | none => simp [hv]
    | some ver =>
      obtain ⟨p, hpa, hroot⟩ := hroots (r, ver) (mem_of_lookup st.roots hv)
      simp only [RootAgreement, formal?_of_name hl] at hroot
      obtain ⟨hst, _, _⟩ := hroot
      have hpa' : a.place r = some p := hpa
      have hvp : v.place r = some p := by rw [hplace]; exact hpa'
      have hm : Term.name x ∈ st.valueReads xs := by
        apply valueReads_of_mem hx
        simp [State.valueReads, hl, hv]
      cases hs : a.store.get? p with
      | none =>
        exfalso
        have hnx := hall _ hm
        have hco : contentIn (evalAll σ v st) ver = none := hst.symm.trans hs
        have hpe : pointEntry σ st v x = none := by simp [pointEntry, hl, hv, hvp, hco]
        have hRl : (pointFrame σ st v a).lookup x = none := pointFrame_lookup_none hpe
        simp [readHolds, readAt, evalVal, constRead, hbound, hRl, hk x hm] at hnx
      | some hd => simp [hv, hpa', hs]

/-! ## Part L7's derivation over part L8's states -/

theorem listSame_eq {α : Type} {eq : α → α → Bool} (h : ∀ a b, eq a b = true → a = b) :
    ∀ l l' : List α, State.listSame eq l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h' => by simp [State.listSame] at h'
  | _ :: _, [], h' => by simp [State.listSame] at h'
  | a :: as, b :: bs, h' => by
    simp only [State.listSame, Bool.and_eq_true] at h'
    rw [h a b h'.1, listSame_eq h as bs h'.2]

theorem binder_same_eq (a b : Binder) (h : (a.var == b.var && a.lo.beq b.lo && a.hi.beq b.hi) = true) :
    a = b := by
  obtain ⟨x, l, u⟩ := a
  obtain ⟨x', l', u'⟩ := b
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [h1, rel_term_beq_eq l l' h2, rel_term_beq_eq u u' h3]

theorem readUse_same_eq (a b : ReadUse) (h : ReadUse.same a b = true) : a = b := by
  obtain ⟨sc, r, t, sel⟩ := a
  obtain ⟨sc', r', t', sel'⟩ := b
  simp only [ReadUse.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [h1, h2, rel_term_beq_eq t t' h3, listSame_eq binder_same_eq sc sc' h4]

/-- In the point frame of an arrival a state covers, the sources of a batch
of reads are those `ReadSources` gives. -/
theorem frameSources_of_covers {st : State σ} {a : ArrivalAt σ} {v : SValuation} {us : List ReadUse}
    (hc : CoversUnder σ st a v) (h : ReadSources σ st v a us) : FrameSources σ st v (pointFrame σ st v a) us := by
  obtain ⟨_, hplace, _, hroots, _⟩ := hc
  refine ⟨fun r hr _ => ?_, fun u hu => ⟨(h u hu).2.1, (h u hu).2.2⟩⟩
  obtain ⟨p, hp, _⟩ := hroots r hr
  rw [hplace, hp] <;> rfl

/-- Folded constants in a frame's stores hold in every frame over them. -/
theorem constantsInStore_stores {τ : RelSetting} {f g : RelFrame τ} (h : ConstantsInStore τ f)
    (he : g.entry = f.entry) (hn : g.now = f.now) : ConstantsInStore τ g := by
  intro x ty k hx
  rw [he, hn]
  exact h x ty k hx

/-- A store that keeps the constants folds them where the one before did. -/
theorem storesFold_kept {a a' : ArrivalAt σ} (h : StoresFold a) (he : a'.entry = a.entry)
    (hk : ConstantsKept σ.toRelSetting a.store a'.store) : StoresFold a' := by
  intro x ty k hx
  obtain ⟨h1, h2⟩ := h x ty k hx
  have hs : a.store.get? ⟨.constant x, []⟩ = a'.store.get? ⟨.constant x, []⟩ :=
    get?_of_same_root ⟨.constant x, []⟩ (hk x ty k hx)
  refine ⟨?_, fun z hd hz hg => h2 z hd hz (hs.trans hg)⟩
  show a'.entry.get? _ = a'.store.get? _
  rw [he, ← hs]
  exact h1

/-- The derivation part L7's statements read for part L8's: its states give
a state with a list of reads and a list of the uses it reads through, it
derives an obligation where `derives` does and the lists hold each of the
obligation's reads, and one describes each frame its state describes in which
each read of the first list reaches what the frame holds and each of the
second has its source, over stores that hold the constants as folded. -/
def readsDerivation (σ : StateSetting) (derives : State σ → Obligation → Bool) : Derivation σ.toRelSetting where
  State := State σ × List Term × List ReadUse
  derives s o := derives s.1 o && (o.rootReads.all fun t => s.2.1.any fun u => Term.beq u t) &&
    o.readUses.all fun u => s.2.2.any (ReadUse.same u)
  models s f := ∃ v, ModelsUnder σ s.1 f v ∧ frameReads σ f s.2.1 = true ∧ FrameSources σ s.1 v f s.2.2 ∧
    ConstantsInStore σ.toRelSetting f

/-- `DerivesSound` gives part L7's `DerivationSound` of `readsDerivation`, so
part L7's statements apply to part L8's derivation. -/
theorem derivesSound_derivationSound {derives : State σ → Obligation → Bool} (h : DerivesSound σ derives) :
    DerivationSound σ.toRelSetting (readsDerivation σ derives) := by
  intro s o f hd hm
  obtain ⟨st, ts, us⟩ := s
  have hd' : (derives st o && (o.rootReads.all fun t => ts.any fun u => Term.beq u t) &&
    o.readUses.all fun u => us.any (ReadUse.same u)) = true := hd
  rw [Bool.and_eq_true, Bool.and_eq_true] at hd'
  obtain ⟨⟨hder, hall⟩, huses⟩ := hd'
  have hm' : ∃ v, ModelsUnder σ st f v ∧ frameReads σ f ts = true ∧ FrameSources σ st v f us ∧
    ConstantsInStore σ.toRelSetting f := hm
  obtain ⟨v, hmod, hreads, hsrc, hconst⟩ := hm'
  apply h st o f v hder hmod ?_ ⟨hsrc.1, fun u hu => ?_⟩ hconst
  · unfold frameReads at hreads ⊢
    rw [List.all_eq_true] at hall hreads ⊢
    intro t ht
    obtain ⟨u, hu, hut⟩ := List.any_eq_true.1 (hall t ht)
    rw [← rel_term_beq_eq u t hut]
    exact hreads u hu
  · obtain ⟨u', hu', hs⟩ := List.any_eq_true.1 (List.all_eq_true.1 huses u hu)
    rw [readUse_same_eq u u' hs]
    exact hsrc.2 u' hu'

/-- What a new fact must give a covering valuation: where its condition
holds, its clause holds in the frame of the state's values wherever its
route test does, and a fact of a value's type names values with contents. -/
def NewFactHolds (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (fact : Fact) : Prop :=
  v.holds fact.cond = true →
    (fact.Selected (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
      Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) fact.stated) ∧
    (fact.source = .type → ∀ x ∈ fact.stated.names, st.isVal x = true →
      (contentIn (evalAll σ v st) x).isSome = true) ∧
    fact.exitDefined σ st (evalAll σ v st) = true

theorem mem_of_mem_zipIdx {α : Type} {x : α} {k : Nat} :
    ∀ {l : List α} {n : Nat}, (x, k) ∈ l.zipIdx n → x ∈ l
  | [], _, h => by simp at h
  | y :: l, n, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx h)

/-! ## Lists of distinct names, and fresh names -/

theorem noRepeat_cons_of {x : String} {xs : List String} (hx : x ∉ xs) (h : noRepeat xs = true) :
    noRepeat (x :: xs) = true := by
  have hc : xs.contains x = false := by
    cases hc : xs.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.1 hc) hx
  show (!xs.contains x && noRepeat xs) = true
  rw [hc, h]
  rfl

/-- Two members of a list with distinct names are one where they have one
name. -/
theorem eq_of_name {α β : Type} (name : α → β) {l : List α} (hn : (l.map name).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (he : name a = name b) : a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · rw [ha] at he
      exact absurd (List.mem_map.2 ⟨b, hb, he.symm⟩) hn.1
    · rw [hb] at he
      exact absurd (List.mem_map.2 ⟨a, ha, he⟩) hn.1
    · exact ih hn.2 ha hb

/-- A fresh name begins with the name it was asked for. -/
theorem go_prefix (U : List String) : ∀ (n : Nat) (x : String),
    ∃ s, (freshName.go U n x).toList = x.toList ++ s
  | 0, x => ⟨[], by rw [List.append_nil]; first | rfl | simp [freshName.go]⟩
  | n + 1, x => by
    rw [RelSubst.go_succ]
    split
    · obtain ⟨s, hs⟩ := go_prefix U n (x ++ "'")
      exact ⟨"'".toList ++ s, by rw [hs, String.toList_append, List.append_assoc]⟩
    · exact ⟨[], (List.append_nil _).symm⟩

/-- A name `State.unused` gives begins with the name asked for. -/
theorem unused_begins (st : State σ) (base : String) (extra : List String) :
    ∃ s, (st.unused base extra).toList = base.toList ++ s := by
  unfold State.unused freshName
  exact go_prefix _ _ base

/-! ## The names of a state -/

theorem has_of_mem {st : State σ} {n : SNode σ} (hn : n ∈ st.nodes) : st.has n.name = true := by
  unfold State.has State.node?
  exact List.find?_isSome.2 ⟨n, hn, by simp⟩

/-- A name no node of a state has has no content. -/
theorem contentIn_of_not_has {v : SValuation} {st : State σ} {y : String} (h : st.has y = false) :
    contentIn (evalAll σ v st) y = none := by
  cases hc : contentIn (evalAll σ v st) y with
  | none => rfl
  | some e =>
    obtain ⟨n, hn, rfl⟩ := node_of_content hc
    rw [has_of_mem hn] at h
    cases h

/-- The inputs a read map supplies under names a state does not have give
nothing for a name it has. -/
theorem batch_fresh {st : State σ} {m : ReadMap} (f : RelFrame σ.toRelSetting)
    (h : ∀ i ∈ m.inputs, st.has i.name = false) {y : String} (hy : st.has y = true) :
    (m.batch σ f).lookup y = none := by
  cases hl : (m.batch σ f).lookup y with
  | none => rfl
  | some o =>
    obtain ⟨i, hi, he⟩ := List.mem_map.1 (mem_of_lookup _ hl)
    have he' : i.name = y := congrArg Prod.fst he
    have hh := h i hi
    rw [he', hy] at hh
    cases hh

theorem has_of_isVer {st : State σ} {x : String} (h : st.isVer x = true) : st.has x = true := by
  unfold State.isVer at h
  unfold State.has
  cases hn : st.node? x with
  | none => rw [hn] at h; simp at h
  | some n => rfl

theorem has_of_tyOf {st : State σ} {x : String} {ty : σ.Ty} (h : st.tyOf x = some ty) : st.has x = true := by
  unfold State.tyOf at h
  unfold State.has
  cases hn : st.node? x with
  | none => rw [hn] at h; cases h
  | some _ => rfl

/-- A path whose subscripts stand for themselves is as it is written. -/
theorem canonical_self {f : String → String} : ∀ (path : SPath), (∀ y ∈ path.subscripts, f y = y) →
    path.canonical f = path
  | [], _ => rfl
  | .field g :: rest, h => congrArg (SStep.field g :: ·) (canonical_self rest h)
  | .payload u g :: rest, h => congrArg (SStep.payload u g :: ·) (canonical_self rest h)
  | .index y :: rest, h => by
    have h1 : f y = y := h y List.mem_cons_self
    have h2 := canonical_self (f := f) rest fun z hz => h z (List.mem_cons_of_mem _ hz)
    show SStep.index (f y) :: SPath.canonical rest f = _
    rw [h1, h2]

mutual
theorem term_beq_refl : ∀ t : Term, Term.beq t t = true
  | .lit .. => by simp [Term.beq]
  | .flt .. => by simp [Term.beq]
  | .name _ => by simp [Term.beq]
  | .entry t => by simp [Term.beq, term_beq_refl t]
  | .field t _ => by simp [Term.beq, term_beq_refl t]
  | .payload t _ _ => by simp [Term.beq, term_beq_refl t]
  | .deref t => by simp [Term.beq, term_beq_refl t]
  | .index t i => by simp [Term.beq, term_beq_refl t, term_beq_refl i]
  | .measure t _ => by simp [Term.beq, term_beq_refl t]
  | .row _ _ args => by simp [Term.beq, terms_beq_refl args]
  | .add a b => by simp [Term.beq, term_beq_refl a, term_beq_refl b]
  | .sub a b => by simp [Term.beq, term_beq_refl a, term_beq_refl b]
  | .mul a b => by simp [Term.beq, term_beq_refl a, term_beq_refl b]

theorem terms_beq_refl : ∀ ts : Terms, Terms.beq ts ts = true
  | .nil => rfl
  | .cons t r => by simp [Terms.beq, term_beq_refl t, terms_beq_refl r]
end

theorem node?_mem {st : State σ} {x : String} {n : SNode σ} (h : st.node? x = some n) :
    n ∈ st.nodes ∧ n.name = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ## The facts a state adds -/

theorem addFact_known (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).known = st.known := by
  unfold State.addFact
  split <;> rfl

theorem addFact_names (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).names = st.names := by
  unfold State.addFact
  split <;> rfl

/-- A fact of a state after an addition is an earlier one or the one added. -/
theorem addFact_mem (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) {f : Fact} (h : f ∈ (st.addFact id c s src route).facts) :
    f ∈ st.facts ∨ f = { id, cond := c, stated := s, source := src, route } := by
  unfold State.addFact at h
  split at h
  · exact Or.inl h
  · rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.1 h)

/-- A fact of a state after a fold that adds facts is an earlier one or one
that some member of the list added. -/
theorem foldl_facts_mem {α : Type} (Q : Fact → α → Prop) (g : State σ → α → State σ) :
    ∀ (l : List α), (∀ st a, a ∈ l → ∀ f ∈ (g st a).facts, f ∈ st.facts ∨ Q f a) →
      ∀ (st : State σ), ∀ f ∈ (l.foldl g st).facts, f ∈ st.facts ∨ ∃ a ∈ l, Q f a
  | [], _, _, _, hf => Or.inl hf
  | a :: l, hg, st, f, hf => by
    rw [List.foldl_cons] at hf
    rcases foldl_facts_mem Q g l (fun st' b hb => hg st' b (List.mem_cons_of_mem _ hb)) (g st a) f hf
      with h | ⟨b, hb, hq⟩
    · exact (hg st a List.mem_cons_self f h).imp id (fun hq => ⟨a, List.mem_cons_self, hq⟩)
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hq⟩

theorem addTypeFacts_nodes (st : State σ) (site x : String) (ty : σ.Ty) :
    (st.addTypeFacts site x ty).nodes = st.nodes := by
  unfold State.addTypeFacts
  rw [foldl_preserves State.nodes]
  intro st' a
  obtain ⟨s, i⟩ := a
  exact addFact_nodes _ _ _ _ _

/-- Type facts read only the named value, including a disjunction of tags. -/
theorem typeFacts_reads {nm : String} {ty : σ.Ty} {s : Stated} (hs : s ∈ typeFacts σ nm ty) :
    ∃ r, s = .rel r ∧ ∀ t ∈ r.reads, t = .name nm := by
  have hfold : ∀ (ws : List String) (r : Rel), (∀ t ∈ r.reads, t = .name nm) →
      ∀ t ∈ (ws.foldl (fun r w => Rel.truth2 .bor r (.isV (.name nm) false w)) r).reads, t = .name nm := by
    intro ws
    induction ws with
    | nil => exact fun _ h => h
    | cons w ws ih =>
      intro r h
      refine ih _ (fun t ht => ?_)
      have ht' : t ∈ r.reads ∨ t = .name nm := by
        simpa [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads] using ht
      exact ht'.elim (h t) id
  have key : ∃ r, s = .rel r ∧ ∀ t ∈ r.reads, t = .name nm := by
    unfold typeFacts at hs
    cases hr : σ.range ty with
    | some p =>
      obtain ⟨lo, hi⟩ := p
      rw [hr] at hs
      simp at hs
      rcases hs with hs | hs <;> subst hs <;>
        exact ⟨_, rfl, fun t ht => by
          simpa [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads] using ht⟩
    | none =>
      rw [hr] at hs
      cases hv : σ.variants ty with
      | none => rw [hv] at hs; simp at hs
      | some vs =>
        rw [hv] at hs
        cases vs with
        | nil => simp at hs
        | cons v vs =>
          simp at hs
          subst hs
          exact ⟨_, rfl, hfold vs _ (fun t ht => by
            simpa [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads] using ht)⟩
  exact key

/-- A type fact cannot stand for either PRE-1 length equation, even
if the two window names happen to coincide. -/
theorem typeFacts_noExit {nm : String} {ty : σ.Ty} {f : Fact}
    (hs : f.stated ∈ typeFacts σ nm ty) : f.backExit = none := by
  cases hd : f.backExit with
  | none => rfl
  | some d =>
    rw [(f.exitClause d hd).2.2] at hs
    obtain ⟨r, eq, reads⟩ := typeFacts_reads hs
    have mem : Term.measure (.name d.exitName) "len" ∈ r.reads := by
      cases h : d.placed <;>
        simp only [BackExit.lengthClause, BackExit.lengthEquation, h, Stated.rel.injEq] at eq <;>
        rw [← eq] <;> simp [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads]
    cases reads _ mem

/-- A clause of a type's facts names the value alone. -/
theorem typeFacts_names {nm : String} {ty : σ.Ty} {s : Stated} (hs : s ∈ typeFacts σ nm ty) :
    ∀ y ∈ s.names, y = nm := by
  obtain ⟨r, rfl, hr⟩ := typeFacts_reads hs
  intro y hy
  have hy' : y ∈ (r.reads.filterMap Term.root?).eraseDups := hy
  obtain ⟨t, ht, hty⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hy')
  rw [hr t ht] at hty
  exact (Option.some.inj hty).symm

/-! ## States with the same nodes, and a covered arrival under a new fact -/

/-- Two states with the same nodes have the same contents under a
valuation: a node's content reads only the nodes and their types. -/
theorem evalAll_of_nodes (v : SValuation) {st st' : State σ} (h : st.nodes = st'.nodes) :
    evalAll σ v st = evalAll σ v st' := by
  have ht : st.tyOf = st'.tyOf := by
    funext x
    unfold State.tyOf State.node?
    rw [h]
  unfold evalAll
  rw [h, ht]

/-- Two states with the same nodes have the same frame of values. -/
theorem frameOf_of_nodes (v : SValuation) {st st' : State σ} (h : st.nodes = st'.nodes)
    (entry now : Store) (history : σ.History) :
    frameOf σ st (evalAll σ v st) entry now history = frameOf σ st' (evalAll σ v st') entry now history := by
  unfold frameOf
  rw [evalAll_of_nodes v h, h]

theorem addRead_nodes_eq (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : (st.addRead id c s src route).nodes = st.nodes := by
  unfold State.addRead
  split
  · exact addFact_nodes_eq st id c s src route
  · rfl

theorem addMapped_nodes_eq (st : State σ) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) : (st.addMapped id s m src route).nodes = st.nodes := by
  unfold State.addMapped
  cases s.checkedValues σ m (route.toList.map Prod.fst) with
  | none => rfl
  | some body => exact addRead_nodes_eq st id [] body src route

theorem checkedExit_some {t st batch : State σ} {info : CallInfo σ} {id : String}
    {body : Stated} {m : ReadMap} {tag : Option String} {d : BackExit}
    (h : t.checkedExit st batch info id body m tag = some d) :
    tag = none ∧ (∃ mapped, body.checkedValues σ m [] = some mapped ∧
      BackExit.atReturn st batch info m body mapped = some d) ∧
    t.readsValues d.lengthClause = true ∧ d.lengthClause.scoped = true ∧
    d.lengthClause.stable = true ∧ t.factSourceOk (d.fact id []) = true := by
  unfold State.checkedExit at h
  obtain ⟨_, route, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨mapped, checked, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, found, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, ok, h⟩ := Option.bind_eq_some_iff.mp h
  have eq : x = d := Option.some.inj h
  subst x
  have valid := of_guard_some ok
  simp only [Bool.and_eq_true] at valid
  exact ⟨of_guard_some route, ⟨mapped, checked, found⟩, valid.1.1.1, valid.1.1.2, valid.1.2, valid.2⟩

theorem addWritten_nodes (t st batch : State σ) (info : CallInfo σ) (id : String)
    (body : Stated) (m : ReadMap) (tag : Option String) :
    (t.addWritten st batch info id body m tag).nodes = t.nodes := by
  unfold State.addWritten
  split
  · unfold State.publishFact State.addFact
    split <;> rfl
  · exact addMapped_nodes_eq _ _ _ _ _ _

theorem coversUnder_publishFact {st : State σ} {a : ArrivalAt σ} {v : SValuation} {f : Fact}
    (hc : CoversUnder σ st a v) (hnew : NewFactHolds σ st a v f) :
    CoversUnder σ (st.publishFact f) a v := by
  unfold State.publishFact State.addFact
  split
  · exact hc
  · obtain ⟨ht, hp, hch, hr, hf⟩ := hc
    refine ⟨ht, hp, hch, hr, ?_⟩
    intro fact hm ha
    rcases List.mem_append.1 hm with hm | hm
    · exact hf fact hm ha
    · rw [List.mem_singleton] at hm
      subst hm
      exact hnew ha

theorem coversUnder_addFact {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {c : Cond} {s : Stated} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v) (hnew : NewFactHolds σ st a v { id, cond := c, stated := s, source := src, route }) :
    CoversUnder σ (st.addFact id c s src route) a v :=
  coversUnder_publishFact hc hnew

theorem coversUnder_addRead {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {c : Cond} {s : Stated} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v) (hnew : NewFactHolds σ st a v { id, cond := c, stated := s, source := src, route }) :
    CoversUnder σ (st.addRead id c s src route) a v := by
  unfold State.addRead
  split
  · exact coversUnder_addFact hc hnew
  · exact hc

/-- A mapped clause added as a fact keeps a covered arrival covered where
the clause over the state's values holds whenever its route test does. -/
theorem coversUnder_addMapped {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {s : Stated} {m : ReadMap} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v)
    (hnew : ∀ body, s.checkedValues σ m (route.toList.map Prod.fst) = some body →
      NewFactHolds σ st a v { id, cond := [], stated := body, source := src, route }) :
    CoversUnder σ (st.addMapped id s m src route) a v := by
  unfold State.addMapped
  cases hb : s.checkedValues σ m (route.toList.map Prod.fst) with
  | none => exact hc
  | some body => exact coversUnder_addRead hc (hnew body hb)

/-- A fold that keeps a state's nodes and keeps a covered arrival covered,
at each step of its list from a state with the first state's nodes, keeps
it covered. -/
theorem coversUnder_foldl {α : Type} {a : ArrivalAt σ} {v : SValuation} (st0 : State σ)
    (g : State σ → α → State σ) :
    ∀ (l : List α), (∀ s x, x ∈ l → s.nodes = st0.nodes ∧ CoversUnder σ s a v →
      (g s x).nodes = st0.nodes ∧ CoversUnder σ (g s x) a v) →
    ∀ (s : State σ), s.nodes = st0.nodes ∧ CoversUnder σ s a v →
      (l.foldl g s).nodes = st0.nodes ∧ CoversUnder σ (l.foldl g s) a v
  | [], _, _, h => h
  | x :: l, hg, s, h => by
    rw [List.foldl_cons]
    exact coversUnder_foldl st0 g l (fun s y hy => hg s y (List.mem_cons_of_mem _ hy)) (g s x)
      (hg s x List.mem_cons_self h)

/-! ## A leg of a choice of targets -/

/-- A guarded read of no value reads nothing. -/
theorem guardRead_unread (t : State σ) (ts : List RefTarget) : t.guardRead ts none = (t, none) := by
  unfold State.guardRead
  cases ts <;> rfl

/-- One leg of `State.mapAlternatives`. -/
def alternativeStep (t : State σ) (ts : List RefTarget) (x ref : String) (ty : σ.Ty)
    (entryVers : String → Option String) (acc : State σ × ReadMap) (atEntry : Bool) : State σ × ReadMap :=
  let (s, m) := acc
  let version := if atEntry then entryVers else t.rootVer
  if (m.requested x atEntry).any List.isEmpty ||
      !ts.all (fun u => (version u.root).any t.isVer) then acc
  else
    let name := s.unused ("observation " ++ ref)
    let known := t.partsKnown m x atEntry
    let m := { m with
      inputs := if (t.alternativeReads known ts version ty).isSome then m.inputs else ⟨name, x, atEntry⟩ :: m.inputs }
    let m := if atEntry then
        { m with entryDeref := fun y => if y == x then some name else m.entryDeref y }
      else { m with deref := fun y => if y == x then some name else m.deref y }
    (s.addNode name (.val (t.alternativeVal known ts version ty)) ty, m)

end StateProof

/-! ## The two statements proved before the pieces -/

/-- STATE-1, second sentence, over the corrected `Models`: the point frame
of an arrival the state covers is a frame it describes, and a sound
derivation finds no such state contradictory: the obligation of `0 < 0`
reads nothing, so `DerivesSound` asks no read of the frame and no source. -/
theorem contradictoryHasNoArrival : ContradictoryHasNoArrival := by
  intro σ derives st hsound hc a hfold hcov
  obtain ⟨v, hv⟩ := hcov
  have h := hsound st Obligation.falsum (pointFrame σ st v a) v hc (StateProof.coversUnder_models hv) rfl
    (StateProof.frameSources_of_covers hv fun u hu => by cases hu)
    (StateProof.constantsInStore_stores hfold rfl rfl)
  simp [ObligationHolds, Obligation.falsum, Holds, falsumRel, evalRel, evalVal, Cmp.eval] at h

/-- CALL-6's rejection: `call6Rejection` names the first route `findSome?`
finds contradictory, in a contract whose entry state is not. -/
theorem call6RejectsContradictoryRoute : Call6RejectsContradictoryRoute := by
  intro σ derives sig resultTy r h
  unfold call6Rejection at h
  cases hu : Uninhabited derives (stateAtEntry σ sig) with
  | true => rw [hu] at h; simp at h
  | false =>
    rw [hu] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨route, posts⟩, hmem, hf⟩ := List.exists_of_findSome?_eq_some h
    refine ⟨rfl, posts, ?_⟩
    simp only at hf
    split at hf
    · rename_i hcon
      cases hf
      exact ⟨hmem, hcon⟩
    · cases hf

end Kernel
