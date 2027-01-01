module

public import Whitefoot.ObligationProblem.RelProof
public import Whitefoot.StateProof.Bounds.Places
public import Whitefoot.DerivationProof.Elaborate

/-!
# The values of a problem's atoms and versions at an arrival

`Env.interp` gives each version of a problem the integers of the content its
node has under a valuation, and each atom its read's integer. A node that has
no owned value there takes what its definition makes of the nodes it names
(`fallback`), so a definition of a version holds whether or not the version
has a value.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
open StateProof

variable {σ : StateSetting}

/-- The integer a version holds along each path. -/
abbrev Mem := List PathVal → Int

/-- The step a field or a payload field selects under the labels. -/
def labelStep (L : Labels) (s : SStep) : Option PathVal :=
  ((Label.ofStep s).bind (labelAt L)).map .sel

/-- A symbolic path under the nodes' integers. -/
def stepsOf (L : Labels) (g : String → Mem) (path : SPath) : List PathVal :=
  path.map fun s => match s with
    | .index x => .sub (g x [])
    | s => (labelStep L s).getD (.sel L.length)

/-- What a construction holds: below each field's step the value the field is
given. -/
def fieldsMem (L : Labels) (g : String → Mem) : List (SStep × String) → Mem
  | [], _ | _ :: _, [] => 0
  | (s, y) :: rest, a :: q => if labelStep L s = some a then g y q else fieldsMem L g rest (a :: q)

/-- The length of the container a path of a node leads to, `g` giving what
each node holds; 0 where none is named. -/
def lenVal (L : Labels) (g : String → Mem) : Option (String × SPath) → Int
  | none => 0
  | some e => g e.1 (stepsOf L g e.2 ++ [.sel ((labelAt L (.measure "len")).getD L.length)])

/-- An offset's value. -/
def ZBound.val (L : Labels) (g : String → Mem) (b : ZBound) : Int :=
  b.names.foldr (fun x z => g x [] + z) (lenVal L g b.len + b.off)

/-- Whether a step of a path is one of a changed place's. -/
def ZoneStep.meets (L : Labels) (val : ZBound → Int) : ZoneStep → PathVal → Bool
  | .field f, s => s.shape == some ((labelAt L (.field f)).getD L.length)
  | .any, s => s.shape == none
  | .span lo hi, .sub x => decide (val lo ≤ x) && hi.all fun h => decide (x < val h)
  | .span _ _, .sel _ => false

def meetsAll (L : Labels) (val : ZBound → Int) : List ZoneStep → List PathVal → Bool
  | [], _ => true
  | _ :: _, [] => false
  | st :: S, s :: q => st.meets L val s && meetsAll L val S q

/-- Whether a path leads to or below a changed place, or reads the word it is. -/
def Zone.hits (σ : StateSetting) (L : Labels) (val : ZBound → Int) (ty : σ.Ty) (z : Zone) (q : List PathVal) : Bool :=
  meetsAll L val z.steps q && match z.word with
    | none => true
    | some (m, bs) =>
      match q[z.steps.length]? with
      | none => false
      | some s => (wordReaders σ L (zoneTy σ ty z.steps) m).contains s.shape && match s, bs with
        | .sub x, some bs => bs.any fun b => decide (val b ≤ x)
        | _, _ => true

/-- What a node without an owned value holds, by its definition. -/
def fallback (E : Env σ) (v : SValuation) (M : List (String × Option Held)) (g : String → Mem) (n : SNode σ) : Mem :=
  match E.copyOf n with
  | some c => fun q => g c.1 (stepsOf E.labels g c.2 ++ q)
  | none =>
    match n.kind with
    | .val (.construct tag fields) => fun q =>
      if (labelAt E.labels .tag).any fun k => decide (q = [.sel k]) then (tag : Int)
      else fieldsMem E.labels g fields q
    | .val (.measure x m) => fun q =>
      match q, labelAt E.labels (.measure m) with
      | [], some k => g x [.sel k]
      | _, _ => 0
    | .ver (.write old place w) => fun q =>
      if Der.isPrefix (stepsOf E.labels g place) q then
        match w with
        | .value y => g y (q.drop (stepsOf E.labels g place).length)
        | _ => 0
      else g old q
    | .ver (.joined j ins) =>
      match (v.took j).bind (ins[·]?) with
      | some y => g y
      | none => match ins with
        | y :: _ => g y
        | [] => fun _ => 0
    | .ver (.cond c choice chosen other) => if v.holds c && choiceHolds M choice then g chosen else g other
    | .ver (.header ..) =>
      match E.headerKept n with
      | some k => fun q => if k.2.any (·.covers (q.map PathVal.shape)) then 0 else g k.1 q
      | none => fun _ => 0
    | .ver (.stored old ..) =>
      match E.growth n with
      | some k => g k.1
      | none => g old
    | .ver (.region old ..) | .ver (.slots old ..) => g old
    | _ => fun _ => 0

/-- What a node holds, over what the nodes it names hold. -/
def nodeMem (E : Env σ) (v : SValuation) (M : List (String × Option Held)) (g : String → Mem) (n : SNode σ) : Mem :=
  match contentValue M n.name with
  | some w => fun q => leaf σ E.labels q w n.ty
  | none => fallback E v M g n

def memIn (l : List (String × Mem)) (x : String) : Mem := (l.lookup x).getD fun _ => 0

def memList (E : Env σ) (v : SValuation) (M : List (String × Option Held)) (ns : List (SNode σ)) :
    List (String × Mem) :=
  ns.foldr (fun n l => (n.name, nodeMem E v M (memIn l) n) :: l) []

theorem subscripts_mem {x : String} {p : SPath} (h : SStep.index x ∈ p) : x ∈ p.subscripts := by
  simp only [SPath.subscripts, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

theorem stepsOf_congr {L : Labels} {g g' : String → Mem} {p : SPath} (h : ∀ x ∈ p.subscripts, g x = g' x) :
    stepsOf L g p = stepsOf L g' p := by
  unfold stepsOf
  refine List.map_congr_left fun s hs => ?_
  cases s with
  | index x =>
    show PathVal.sub (g x []) = PathVal.sub (g' x [])
    rw [h x (subscripts_mem hs)]
  | field f => rfl
  | payload w f => rfl

theorem fieldsMem_congr {L : Labels} {g g' : String → Mem} : ∀ {fields : List (SStep × String)},
    (∀ x ∈ fields.map (·.2), g x = g' x) → fieldsMem L g fields = fieldsMem L g' fields
  | [], _ => by funext q; cases q <;> rfl
  | (s, y) :: rest, h => by
    funext q
    cases q with
    | nil => rfl
    | cons a q =>
      simp only [fieldsMem]
      rw [h y (by simp), fieldsMem_congr (fields := rest) fun x hx => h x (by
        simp only [List.map_cons, List.mem_cons]; exact Or.inr hx)]

/-- What a node is a copy of is a node it reads. -/
theorem copyOf_reads {E : Env σ} {n : SNode σ} {c : String × SPath} (h : E.copyOf n = some c) :
    c.1 ∈ n.reads ∧ ∀ y ∈ c.2.subscripts, y ∈ n.reads := by
  unfold Env.copyOf at h
  obtain ⟨h1, _⟩ := Option.filter_eq_some_iff.1 h
  cases n with
  | mk name kind ty =>
    dsimp only at h1
    split at h1
    · cases h1
      exact ⟨List.mem_cons_self, fun y hy => List.mem_cons_of_mem _ hy⟩
    · cases h1
      exact ⟨by simp [SNode.reads], fun y hy => by simp [SPath.subscripts] at hy⟩
    · cases h1
      exact ⟨by simp [SNode.reads], fun y hy => by simp [SPath.subscripts] at hy⟩
    · cases h1

/-- The version a header's keeps the content of is one it reads. -/
theorem headerKept_reads {E : Env σ} {n : SNode σ} {k : String × List Der.ChangedShape} (h : E.headerKept n = some k) :
    k.1 ∈ n.reads := by
  obtain ⟨name, kind, ty⟩ := n
  unfold Env.headerKept at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      simp [SNode.reads]
    · cases h
  · cases h

/-- The version a call that makes a window grow keeps the content of is the one
before the call. -/
theorem growth_before {E : Env σ} {name old : String} {call : TableCall} {k : Nat} {t : TableTarget} {ty : σ.Ty}
    {g : String × SPath × List ChangedPlace} (h : E.growth ⟨name, .ver (.stored old call k t), ty⟩ = some g) :
    g.1 = t.before := by
  unfold Env.growth at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
    rfl
  · cases h

theorem growth_reads {E : Env σ} {n : SNode σ} {g : String × SPath × List ChangedPlace} (h : E.growth n = some g) :
    g.1 ∈ n.reads := by
  obtain ⟨name, kind, ty⟩ := n
  have h0 := h
  unfold Env.growth at h
  dsimp only at h
  split at h
  · rw [growth_before h0]
    simp [SNode.reads, TableTarget.reads]
  · cases h

theorem fallback_congr {E : Env σ} {v : SValuation} {M : List (String × Option Held)} {g g' : String → Mem}
    {n : SNode σ} (h : ∀ y ∈ n.reads, g y = g' y) : fallback E v M g n = fallback E v M g' n := by
  unfold fallback
  cases hc : E.copyOf n with
  | some c =>
    obtain ⟨h1, h2⟩ := copyOf_reads hc
    dsimp only
    rw [h _ h1, stepsOf_congr fun x hx => h x (h2 x hx)]
  | none =>
    cases n with
    | mk name kind ty =>
      dsimp only
      split
      · next tag fields => rw [fieldsMem_congr (fields := fields) fun x hx => h x hx]
      · next x m => rw [h x (by simp [SNode.reads])]
      · next old place w =>
        have h1 : ∀ x ∈ place.subscripts, g x = g' x := fun x hx =>
          h x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        rw [stepsOf_congr h1, h old List.mem_cons_self]
        cases w with
        | value y =>
          simp only [h y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))]
        | _ => rfl
      · next j ins =>
        cases hy : (v.took j).bind (ins[·]?) with
        | none =>
          cases ins with
          | nil => rfl
          | cons y rest => exact h y List.mem_cons_self
        | some y =>
          obtain ⟨i, _, hi⟩ := rel_bind_some hy
          dsimp only
          rw [h y (List.mem_of_getElem? hi)]
      · next c choice chosen other =>
        rw [h chosen List.mem_cons_self, h other (List.mem_cons_of_mem _ List.mem_cons_self)]
      · split
        · next k hk => rw [h k.1 (headerKept_reads hk)]
        · rfl
      · split
        · next k hk => exact h k.1 (growth_reads hk)
        · exact h _ List.mem_cons_self
      · exact h _ List.mem_cons_self
      · exact h _ List.mem_cons_self
      · rfl

theorem nodeMem_congr {E : Env σ} {v : SValuation} {M : List (String × Option Held)} {g g' : String → Mem}
    {n : SNode σ} (h : ∀ y ∈ n.reads, g y = g' y) : nodeMem E v M g n = nodeMem E v M g' n := by
  unfold nodeMem
  rw [fallback_congr h]

theorem memIn_self (k : String) (m : Mem) (l : List (String × Mem)) : memIn ((k, m) :: l) k = m := by
  unfold memIn
  rw [List.lookup_cons, beq_iff_eq.2 (rfl : k = k)]
  all_goals rfl

theorem memIn_ne {k y : String} (m : Mem) (l : List (String × Mem)) (h : y ≠ k) :
    memIn ((k, m) :: l) y = memIn l y := by
  have hb : (y == k) = false := by simpa using h
  unfold memIn
  simp only [List.lookup_cons, hb]

/-- Each node holds what `nodeMem` gives it over what all the nodes hold. -/
theorem memList_fix (E : Env σ) (v : SValuation) (M : List (String × Option Held)) :
    ∀ (ns : List (SNode σ)), noRepeat (ns.map (·.name)) = true → readsOlder ns = true →
      ∀ n ∈ ns, memIn (memList E v M ns) n.name = nodeMem E v M (memIn (memList E v M ns)) n
  | [], _, _, n, hn => by cases hn
  | m :: rest, hnr, hro, n, hn => by
    obtain ⟨hm, hnr'⟩ := noRepeat_cons hnr
    obtain ⟨hreads, hro'⟩ := readsOlder_cons hro
    have hcons : memList E v M (m :: rest) =
        (m.name, nodeMem E v M (memIn (memList E v M rest)) m) :: memList E v M rest := rfl
    have hrest : ∀ y, (∃ k ∈ rest, k.name = y) →
        memIn (memList E v M (m :: rest)) y = memIn (memList E v M rest) y := by
      rintro y ⟨k, hk, he⟩
      rw [hcons]
      apply memIn_ne
      rw [← he]
      exact ne_of_noRepeat hm hk
    rcases List.mem_cons.1 hn with he | hn'
    · rw [he]
      have h1 : memIn (memList E v M (m :: rest)) m.name = nodeMem E v M (memIn (memList E v M rest)) m := by
        rw [hcons, memIn_self]
      rw [h1]
      exact nodeMem_congr fun y hy => (hrest y (hreads y hy)).symm
    · rw [hrest n.name ⟨n, hn', rfl⟩, memList_fix E v M rest hnr' hro' n hn']
      exact nodeMem_congr fun y hy => (hrest y (readsOlder_mem rest hro' n hn' y hy)).symm

/-! ## The interpretation -/

/-- The case of a join an arrival took, one past its inputs where it took
none. -/
def Env.joinVal (E : Env σ) (v : SValuation) (j : String) : Nat :=
  match v.took j with
  | some i => if i < E.arity j then i else E.arity j
  | none => E.arity j

/-- Whether a condition holds of the cases taken. -/
def Env.caseHolds (E : Env σ) (v : SValuation) (c : Cond) : Bool := c.all fun t => E.joinVal v t.join == t.input

/-- The way a conditional version was made, and the alternative a read through a
reference took. -/
def Env.selectVal (E : Env σ) (v : SValuation) (M : List (String × Option Held)) (x : String) : Nat :=
  match E.st.node? x with
  | some ⟨_, .val (.refRead reads selection), _⟩ => reads.findIdx (RefRead.selected (selection.origin v.took) v M)
  | some ⟨_, .ver (.cond c choice _ _), _⟩ =>
    if v.holds c && choiceHolds M choice then 0
    else (E.selectCases x).tail.findIdx (E.caseHolds v) + 1
  | _ => 0

/-- What the nodes hold. -/
def Env.mem (E : Env σ) (v : SValuation) (M : List (String × Option Held)) : String → Mem :=
  memIn (memList E v M E.st.nodes)

/-- What a construction holds with its first `k` fields left out. -/
def partMem (E : Env σ) (g : String → Mem) (x : String) (k : Nat) : Mem := fun q =>
  match E.st.node? x, q with
  | some ⟨_, .val (.construct _ fields), _⟩, a :: _ =>
    if (fields.take k).any fun f => decide (labelStep E.labels f.1 = some a) then 0 else g x q
  | _, _ => g x q

/-- What the alternative `i` of a read through a reference gives, where `h` gives
the content of the version it reads. -/
def altMem (E : Env σ) (g : String → Mem) (h : VerKey → Mem) (x : String) (i : Nat) : Mem :=
  match E.st.node? x with
  | some ⟨_, .val (.refRead reads _), _⟩ =>
    match reads[i]? with
    | some r => fun q => h (E.along r.target.cond r.version) (stepsOf E.labels g r.path ++ q)
    | none => fun _ => 0
  | _ => fun _ => 0

/-- What a conditional version holds where its condition does. Elsewhere it is
the content the write under the condition is made over, so that what the
problem says of that write holds in either case. `t` gives the same of the older
versions. -/
def takenMem (E : Env σ) (v : SValuation) (M : List (String × Option Held)) (g t : String → Mem) (n : SNode σ) : Mem :=
  match n.kind with
  | .ver (.cond c choice _ other) =>
    if v.holds c && choiceHolds M choice then g n.name
    else match E.along c other with
      | .node y => g y
      | .taken y => t y
      | _ => g n.name
  | _ => g n.name

def takenList (E : Env σ) (v : SValuation) (M : List (String × Option Held)) (g : String → Mem) :
    List (SNode σ) → List (String × Mem)
  | [] => []
  | n :: rest => (n.name, takenMem E v M g (memIn (takenList E v M g rest)) n) :: takenList E v M g rest

/-- What a version that is a node's holds. -/
def wholeMem (E : Env σ) (v : SValuation) (M : List (String × Option Held)) : VerKey → Mem
  | .node x => E.mem v M x
  | .taken x => memIn (takenList E v M (E.mem v M) E.st.nodes) x
  | _ => fun _ => 0

def verMem (E : Env σ) (v : SValuation) (M : List (String × Option Held)) : VerKey → Mem
  | .node x => E.mem v M x
  | .raw x =>
    match E.st.node? x with
    | some n => fun q => leafHeld σ E.labels (frameHeld σ M n) n.ty q
    | none => fun _ => 0
  | .part x k => partMem E (E.mem v M) x k
  | .alt x i => altMem E (E.mem v M) (wholeMem E v M) x i
  | .taken x => wholeMem E v M (.taken x)
  | .app i =>
    match E.doms[i]? with
    | some d => rowMem E.labels d
    | none => fun _ => 0

def Env.versMem (E : Env σ) (v : SValuation) (M : List (String × Option Held)) (k : Nat) : Mem :=
  match E.vers[k]? with
  | some key => verMem E v M key
  | none => fun _ => 0

/-- The domain predicates' truth at integers. -/
def Env.domHolds (E : Env σ) (k : Nat) (zs : List Int) : Bool :=
  match E.doms[k]? with
  | some d => d.holds zs
  | none => false

open Classical in
/-- The value of an atom, over the values of the atoms before it. -/
noncomputable def keyVal (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held))
    (val : Der.Atom → Int) : Key → Int
  | .read k p => E.versMem v M k (p.map (Der.Step.val val))
  | .term s => (evalInt σ.toRelSetting f (s.fill val)).getD 0
  | .made s => if (evalInt σ.toRelSetting f (s.fill val)).isSome then 1 else 0
  | .join j => E.joinVal v j
  | .select x => E.selectVal v M x
  | .ex x => if (contentValue M x).isSome then 1 else 0
  | .holds l => if l.holds { val, mem := E.versMem v M, dom := E.domHolds } then 1 else 0
  | .cond c => if v.holds c then 1 else 0

noncomputable def valList (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held)) :
    List Key → List Int → List Int
  | [], acc => acc
  | k :: ks, acc => valList E f v M ks (acc ++ [keyVal E f v M (fun a => acc.getD a 0) k])

noncomputable def Env.val (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held))
    (a : Der.Atom) : Int := (valList E f v M E.keys []).getD a 0

noncomputable def Env.interp (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held)) : Interp where
  val := E.val f v M
  mem := E.versMem v M
  dom := E.domHolds

theorem valList_prefix (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held)) :
    ∀ (ks : List Key) (acc : List Int) (a : Nat), a < acc.length →
      (valList E f v M ks acc).getD a 0 = acc.getD a 0
  | [], _, _, _ => rfl
  | k :: ks, acc, a, h => by
    simp only [valList]
    rw [valList_prefix E f v M ks _ a (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

mutual
theorem Spelled.fill_congr {val val' : Der.Atom → Int} {i : Nat} (h : ∀ a < i, val a = val' a) :
    ∀ s : Spelled, s.atomsBelow i = true → s.fill val = s.fill val'
  | .term _, _ => rfl
  | .int b s e, hs => by
    simp only [Spelled.atomsBelow] at hs
    simp only [Spelled.fill]
    rw [Der.Elaborate.eval_congr fun a ha => h a (of_decide_eq_true (List.all_eq_true.1 hs a ha))]
  | .row q tys args, hs => by
    simp only [Spelled.atomsBelow] at hs
    simp only [Spelled.fill, SpelledArgs.fill_congr h args hs]
  | .add a b, hs | .sub a b, hs | .mul a b, hs => by
    simp only [Spelled.atomsBelow, Bool.and_eq_true] at hs
    simp only [Spelled.fill, Spelled.fill_congr h a hs.1, Spelled.fill_congr h b hs.2]

theorem SpelledArgs.fill_congr {val val' : Der.Atom → Int} {i : Nat} (h : ∀ a < i, val a = val' a) :
    ∀ s : SpelledArgs, s.atomsBelow i = true → s.fill val = s.fill val'
  | .nil, _ => rfl
  | .cons s r, hs => by
    simp only [SpelledArgs.atomsBelow, Bool.and_eq_true] at hs
    simp only [SpelledArgs.fill, Spelled.fill_congr h s hs.1, SpelledArgs.fill_congr h r hs.2]
end

theorem keyVal_congr {E : Env σ} {f : RelFrame σ.toRelSetting} {v : SValuation} {M : List (String × Option Held)}
    {val val' : Der.Atom → Int} {k : Key} {i : Nat}
    (hk : k.below i = true) (h : ∀ a < i, val a = val' a) : keyVal E f v M val k = keyVal E f v M val' k := by
  cases k with
  | read n p =>
    simp only [keyVal]
    rw [Der.Elaborate.path_congr fun a ha => h a (by simpa using List.all_eq_true.1 hk a ha)]
  | term s =>
    simp only [keyVal]
    rw [Spelled.fill_congr h s hk]
  | made s =>
    simp only [keyVal]
    rw [Spelled.fill_congr h s hk]
  | holds l =>
    simp only [keyVal]
    rw [propext (Der.Elaborate.holds_congr (J := ⟨val', E.domHolds, E.versMem v M⟩)
      (J' := ⟨val, E.domHolds, E.versMem v M⟩) rfl rfl l
      fun a ha => h a (of_decide_eq_true (List.all_eq_true.1 hk a ha)))]
  | _ => rfl

/-- Each atom of an ordered list has its key's value. -/
theorem valList_key (E : Env σ) (f : RelFrame σ.toRelSetting) (v : SValuation) (M : List (String × Option Held)) :
    ∀ (ks : List Key) (acc : List Int),
      (∀ (i : Nat) (k : Key), ks[i]? = some k → k.below (acc.length + i) = true) →
      ∀ (i : Nat) (k : Key), ks[i]? = some k →
        (valList E f v M ks acc).getD (acc.length + i) 0 =
          keyVal E f v M (fun a => (valList E f v M ks acc).getD a 0) k
  | [], _, _, _, _, h => by simp at h
  | k0 :: ks, acc, ho, i, k, h => by
    cases i with
    | zero =>
      cases (show some k0 = some k by simpa using h)
      have h1 := ho 0 k0 rfl
      simp only [valList, Nat.add_zero]
      rw [valList_prefix E f v M ks _ acc.length (by simp)]
      rw [show (acc ++ [keyVal E f v M (fun a => acc.getD a 0) k0]).getD acc.length 0 =
        keyVal E f v M (fun a => acc.getD a 0) k0 by simp [List.getD_eq_getElem?_getD]]
      refine keyVal_congr (i := acc.length) h1 fun a ha => ?_
      rw [valList_prefix E f v M ks _ a (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ha]
    | succ i =>
      have h' : ks[i]? = some k := by simpa using h
      have hl : (acc ++ [keyVal E f v M (fun a => acc.getD a 0) k0]).length = acc.length + 1 := by simp
      have ih := valList_key E f v M ks (acc ++ [keyVal E f v M (fun a => acc.getD a 0) k0])
        (fun j k' hj => by
          have h2 := ho (j + 1) k' (by simpa using hj)
          rw [hl, show acc.length + 1 + j = acc.length + (j + 1) by omega]
          exact h2) i k h'
      rw [hl, show acc.length + 1 + i = acc.length + (i + 1) by omega] at ih
      simpa only [valList] using ih

mutual
theorem Spelled.same_eq : ∀ s t : Spelled, s.same t = true → s = t
  | .term a, t, h => by
    cases t with
    | term b =>
      simp only [Spelled.same] at h
      rw [rel_term_beq_eq _ _ h]
    | _ => simp [Spelled.same] at h
  | .int b s e, t, h => by
    cases t with
    | int b' s' e' =>
      simp only [Spelled.same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl
    | _ => simp [Spelled.same] at h
  | .row q tys args, t, h => by
    cases t with
    | row q' tys' args' =>
      simp only [Spelled.same, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      rw [SpelledArgs.same_eq args args' h]
    | _ => simp [Spelled.same] at h
  | .add a b, t, h => by
    cases t with
    | add a' b' =>
      simp only [Spelled.same, Bool.and_eq_true] at h
      rw [Spelled.same_eq a a' h.1, Spelled.same_eq b b' h.2]
    | _ => simp [Spelled.same] at h
  | .sub a b, t, h => by
    cases t with
    | sub a' b' =>
      simp only [Spelled.same, Bool.and_eq_true] at h
      rw [Spelled.same_eq a a' h.1, Spelled.same_eq b b' h.2]
    | _ => simp [Spelled.same] at h
  | .mul a b, t, h => by
    cases t with
    | mul a' b' =>
      simp only [Spelled.same, Bool.and_eq_true] at h
      rw [Spelled.same_eq a a' h.1, Spelled.same_eq b b' h.2]
    | _ => simp [Spelled.same] at h

theorem SpelledArgs.same_eq : ∀ s t : SpelledArgs, s.same t = true → s = t
  | .nil, t, h => by
    cases t with
    | nil => rfl
    | cons _ _ => simp [SpelledArgs.same] at h
  | .cons s r, t, h => by
    cases t with
    | nil => simp [SpelledArgs.same] at h
    | cons s' r' =>
      simp only [SpelledArgs.same, Bool.and_eq_true] at h
      rw [Spelled.same_eq s s' h.1, SpelledArgs.same_eq r r' h.2]
end

theorem Key.same_eq {a b : Key} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp only [Key.same, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · rw [Spelled.same_eq _ _ h]
  · rw [Spelled.same_eq _ _ h]
  all_goals rw [h]

theorem key_ok {E : Env σ} {k : Key} {a : Der.Atom} (h : E.key k = .ok a) : E.keys[a]? = some k := by
  unfold Env.key at h
  split at h
  · next n hn =>
    cases h
    obtain ⟨y, h1, h2⟩ := findAt_spec hn
    rw [h1, Key.same_eq h2]
  · cases h

theorem ver_ok {E : Env σ} {k : VerKey} {n : Nat} (h : E.ver k = .ok n) : E.vers[n]? = some k := by
  unfold Env.ver at h
  split at h
  · next m hm =>
    cases h
    obtain ⟨y, h1, h2⟩ := findAt_spec hm
    rw [h1, beq_iff_eq.1 h2]
  · cases h

theorem sameTys_eq (laws : StateLaws σ) : ∀ {a b : List σ.Ty}, sameTys σ a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [sameTys, Bool.and_eq_true] at h
    rw [laws.same_ty _ _ h.1, sameTys_eq laws h.2]

theorem dom_ok (laws : StateLaws σ) {E : Env σ} {d : DomKey σ} {k : Nat} (h : E.dom d = .ok k) :
    E.doms[k]? = some d := by
  unfold Env.dom at h
  split at h
  · next m hm =>
    cases h
    obtain ⟨y, h1, h2⟩ := findAt_spec hm
    obtain ⟨r, t, a, m⟩ := y
    obtain ⟨r', t', a', m'⟩ := d
    simp only [DomKey.same, Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h2
    subst h3 h4
    rw [h1, sameTys_eq laws h5, sameTys_eq laws h6]
  · cases h

/-- Each atom's value is its key's. -/
theorem Env.val_key {E : Env σ} (ho : keysOrdered E.keys = true) (f : RelFrame σ.toRelSetting) (v : SValuation)
    (M : List (String × Option Held)) {k : Key} {a : Der.Atom} (h : E.keys[a]? = some k) :
    E.val f v M a = keyVal E f v M (E.val f v M) k := by
  have h1 := valList_key E f v M E.keys [] (fun i k hk => by
    have h2 := List.all_eq_true.1 ho (k, i) (List.mk_mem_zipIdx_iff_getElem?.2 hk)
    simpa using h2) a k h
  rw [List.length_nil, Nat.zero_add] at h1
  exact h1

theorem Env.mem_ok {E : Env σ} (v : SValuation) (M : List (String × Option Held)) {k : VerKey} {n : Nat}
    (h : E.ver k = .ok n) : E.versMem v M n = verMem E v M k := by
  unfold Env.versMem
  rw [ver_ok h]

end Kernel.ObligationProblem
