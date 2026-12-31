module

public import Whitefoot.DescribeProof.Expressions.LaterUses

/-!
# The entries of a map that a key set selects (part L8, #2230)

A borrow `&m^[keys^]` finds the map's place and the set's, and reads the set once
[PRE-1, REF-1]. Its acts form a reference to each place, read the set's length through
the second, and select the entries through both. The row and the acts then have one
value: the entries at the set's keys, in the order of insertion, with the key sets both
references carry and the set's own place (`Sel.entries`, `Sel.capture`).

- `keys_whole`: a value read as a key set has every part, so the row and the arrival
  read the same one.
- `selected_typed`: the entries lie apart, since the keys differ, and the reference has
  them typed where the map's entries are.
- `entries_taken`, `entries_named`: the act that selects.
- `selection_named`: the read of the length and that act, after both references are
  formed. What it takes of the state there is `SelectionFacts`.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

/-! ## A key set as a value -/

theorem parts_whole : ∀ ps : Parts, (∀ x ∈ ps.toList, ∃ b s z, x = some (.int b s z)) → ps.complete = true
  | .nil, _ => rfl
  | .vacant r, h => by
    obtain ⟨_, _, _, is⟩ := h none (by simp [Parts.toList])
    cases is
  | .full v r, h => by
    obtain ⟨_, _, _, is⟩ := h (some v) (by simp [Parts.toList])
    cases is
    simp [Parts.complete, Owned.complete, parts_whole r fun x mem => h x (by simp [Parts.toList, mem])]

/-- A value read as a key set has every part. -/
theorem keys_whole {v : Owned} {keys : Prelude.KeySet} (h : Prelude.KeySet.ofOwned v = some keys) :
    v.complete = true := by
  obtain ⟨ps, rfl, each⟩ := Prelude.KeySet.ofOwned_parts h
  rw [Owned.complete]
  exact parts_whole ps each

theorem keys_distinct {keys : Prelude.KeySet} (valid : keys.valid = true) : keys.keys.Nodup := by
  unfold Prelude.KeySet.valid at valid
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.2

theorem keys_fewer {keys : Prelude.KeySet} (valid : keys.valid = true) : keys.keys.length < 2 ^ 64 := by
  unfold Prelude.KeySet.valid at valid
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.1

/-! ## The entries lie apart -/

theorem entry_apart {p : Place} {a b : Prelude.MapKey} (ne : a ≠ b) :
    (p.entry a).overlaps (p.entry b) = false := by
  have uncovered : ∀ {a b : Prelude.MapKey}, a ≠ b → (p.entry a).covers (p.entry b) = false := by
    intro a b ne
    cases h : (p.entry a).covers (p.entry b) with
    | false => rfl
    | true =>
      unfold Place.covers at h
      rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix] at h
      have inside : p.path ++ [Layout.slots, Sparse.index a] <+: p.path ++ [Layout.slots, Sparse.index b] := h.2
      have same := List.append_cancel_left (inside.eq_of_length (by simp))
      exact absurd (Sparse.index_injective (List.cons.inj (List.cons.inj same).2).1) ne
  unfold Place.overlaps
  rw [uncovered ne, uncovered (Ne.symm ne)]
  rfl

theorem entries_apart (p : Place) : ∀ {keys : List Prelude.MapKey}, keys.Nodup → placesApart (keys.map p.entry) = true
  | [], _ => rfl
  | k :: ks, h => by
    obtain ⟨out, rest⟩ := List.nodup_cons.1 h
    rw [List.map_cons, placesApart, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun q mem => ?_, entries_apart p rest⟩
    obtain ⟨k', mem, rfl⟩ := List.mem_map.1 mem
    have ne : k ≠ k' := fun is => out (by
      rw [is]
      assumption)
    simp [entry_apart ne]

section State

variable {σ : StateSetting}

/-- The entries at the keys of a set are what a reference to selected entries holds,
where each has a value of the entry type. -/
theorem selected_typed {target el : σ.Ty} {s : Store} {p : Place} {keys : Prelude.KeySet} (ks : List Place)
    (valid : keys.valid = true) (view : (σ.entryElement target).isSome = true) (element : σ.element target = some el)
    (holds : ∀ key ∈ keys.keys, ∃ w, ownedAt s (p.entry key) = some w ∧ typedHeld σ (.owned w) el = true) :
    captureTyped σ target (some .run) s p ((Sel.entries p keys).capture ks) = true := by
  have parts : captureTyped σ target (some .run) s p ((Sel.entries p keys).capture ks) =
      (true && p == p && placesApart (keys.keys.map p.entry) && (σ.entryElement target).isSome == true &&
        (σ.element target).any fun el => (keys.keys.map p.entry).all fun q =>
          p.covers q && (ownedAt s q).any fun w => typedHeld σ (.owned w) el) := rfl
  rw [parts, entries_apart p (keys_distinct valid), view, element, beq_self_eq_true]
  show ((keys.keys.map p.entry).all fun q => p.covers q && (ownedAt s q).any fun w => typedHeld σ (.owned w) el) = true
  refine List.all_eq_true.2 fun q mem => ?_
  obtain ⟨key, inside, rfl⟩ := List.mem_map.1 mem
  obtain ⟨w, there, fits⟩ := holds key inside
  rw [there, Bool.and_eq_true]
  exact ⟨covers_append p _, fits⟩

/-! ## The act that selects -/

theorem canonTerm_name (st : State σ) (x : String) : st.canonTerm (.name x) = .name (st.canon x) := by
  have listed : x ∈ (Term.name x).names := by
    have reads : (Term.name x).reads = [.name x] := by
      simp [Term.reads, Term.norm, Term.normAt, Term.formedReads]
    unfold Term.names
    rw [List.mem_eraseDups, reads]
    simp [Term.root?]
  unfold State.canonTerm
  rw [Term.substMany, lookup_renamed _ listed]

/-- A name of an integer, as the extent an act carries, has its value. -/
theorem count_value {st : State σ} (well : st.WellFormed = true) {v : SValuation} {x : String} {b : Nat} {s : Bool}
    {z : Int} (isVal : st.isVal (st.canon x) = true)
    (content : contentIn (evalAll σ v st) (st.canon x) = some (.owned (.int b s z))) (entry now : Store)
    (history : σ.History) :
    evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.canonTerm (.name x)) = some z := by
  rw [canonTerm_name]
  obtain ⟨n, sv, node, kind⟩ := isVal_iff.1 isVal
  obtain ⟨mem, called⟩ := node?_mem node
  rw [← called] at content ⊢
  unfold evalInt
  rw [evalVal_node well mem kind content entry now history]
  rfl

variable {st : State σ} {a : ArrivalAt σ} {name len map set count : String} {ty target : σ.Ty}
  {p q : Place} {ms ss : List Place} {keys : Prelude.KeySet}

/-- The act that selects makes a reference to entries. -/
theorem entries_refers {extent : Term} (formed : (Act.entries name len map set ty extent : Act σ).formedIn st = true) :
    ∃ target, σ.referent ty = some target ∧ (σ.entryElement target).isSome = true := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have formed := formed.1.2.2
  unfold State.entriesFormed at formed
  obtain ⟨tc, cells, formed⟩ := (Option.any_eq_true _ _).1 formed
  rw [Bool.and_eq_true] at formed
  obtain ⟨_, _, formed⟩ := (Option.any_eq_true _ _).1 formed.2
  rw [Bool.and_eq_true] at formed
  obtain ⟨_, _, formed⟩ := (Option.any_eq_true _ _).1 formed.2
  obtain ⟨view, viewed, _⟩ := (Option.any_eq_true _ _).1 formed
  obtain ⟨target, refers, viewed⟩ := Option.bind_eq_some_iff.1 viewed
  refine ⟨target, refers, ?_⟩
  unfold StateSetting.entryElement
  rw [cells, Option.bind_some, viewed]
  rfl

/-- The act that selects the entries is taken where both references are valid and hold
the map's place and the set's, the set there has the keys, and the value its name has as
input is the entries at them. The name then stands for that value. -/
theorem entries_taken (laws : StateLaws σ) (well : st.WellFormed = true) {v : SValuation}
    (formed : (Act.entries name len map set ty (.name count) : Act σ).formedIn st = true)
    (refers : σ.referent ty = some target) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length map).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (validMap : referenceValid st a v map = true) (validSet : referenceValid st a v set = true)
    (heldMap : contentIn (evalAll σ v st) (st.canon map) = some (.ref p ms))
    (heldSet : contentIn (evalAll σ v st) (st.canon set) = some (.ref q ss))
    (stored : (ownedAt a.store p).isSome = true)
    (there : (ownedAt a.store q).bind Prelude.KeySet.ofOwned = some keys)
    (typed : captureTyped σ target (some .run) a.store p ((Sel.entries p keys).capture (ms ++ ss ++ [q])) = true)
    (extent : contentIn (evalAll σ v st) (st.canon count) =
      some (.owned (.int 64 false (Int.ofNat keys.keys.length))))
    (counted : σ.typed (.int 64 false (Int.ofNat keys.keys.length)) (σ.int 64 false) = true)
    (own : v.own name = some ((Sel.entries p keys).capture (ms ++ ss ++ [q]))) :
    ActTaken σ st v a a (.entries name len map set ty (.name count)) ∧
      contentIn (evalAll σ v (st.perform (.entries name len map set ty (.name count))))
        ((st.perform (.entries name len map set ty (.name count))).canon name) =
          some ((Sel.entries p keys).capture (ms ++ ss ++ [q])) ∧
      (st.perform (.entries name len map set ty (.name count))).isVal
        ((st.perform (.entries name len map set ty (.name count))).canon name) = true := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, freshLen⟩, apart⟩, _⟩, _⟩, reads⟩, _⟩, _⟩, _⟩, each⟩ := formed'
  have mem : t ∈ st.targetsOf st.nodes.length map :=
    (List.mem_filter.1 (one.symm ▸ List.mem_singleton.2 rfl : t ∈ _)).1
  obtain ⟨ver, atVer⟩ := Option.isSome_iff_exists.1 (each t mem).2
  have isVal : st.isVal (st.canon count) = true := by
    rw [canonTerm_name] at reads
    unfold State.termReadsValues at reads
    rw [Bool.and_eq_true, List.all_eq_true] at reads
    refine reads.2 _ ?_
    have reads_ : (Term.name (st.canon count)).reads = [.name (st.canon count)] := by
      simp [Term.reads, Term.norm, Term.normAt, Term.formedReads]
    unfold Term.names
    rw [List.mem_eraseDups, reads_]
    simp [Term.root?]
  have measured := count_value well isVal extent a.entry a.store a.history
  have selected : mapEntriesAt σ st v a name map set ty (st.canonTerm (.name count)) = true := by
    unfold mapEntriesAt
    dsimp only
    rw [refers, heldMap, heldSet]
    dsimp only
    rw [stored, there, Option.any_some, validMap, validSet, typed, own, measured]
    have self : ∀ h : Held, sameHeld (some h) (some h) = true := fun h => by
      cases h <;> simp [sameHeld, Held.same]
    rw [self]
    simp
  obtain ⟨g, own', fits⟩ := mapEntriesAt_fits selected
  rw [own] at own'
  cases own'
  obtain ⟨nodes, content, isVal⟩ := run_formed laws well (r := p.keyedBase) (es := keys.keys.map p.entry)
    (ks := ms ++ ss ++ [q]) (e := st.canonTerm (.name count))
    (ts := (st.targetsOf st.nodes.length map).filterMap (st.entriesTarget (st.canon map) (st.canon set)))
    (t := { t with ver, capture := .entries (st.canon map) (st.canon set), projection := st.projectionOf t.root })
    rfl formed fresh freshLen (bne_iff_ne.1 apart) refers (found_part (fun x y made => by
      unfold State.entriesTarget at made
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 made
      rfl) (by
      unfold State.entriesTarget
      rw [atVer, Option.map_some]) _ one) rfl own (fits _ rfl) (by rw [List.length_map]; exact counted)
  exact ⟨⟨rfl, nodes, selected⟩, content, isVal⟩

/-- `entries_taken` for every valuation the acts before admit, whatever inputs of its
own the act is taken with. -/
theorem entries_named (laws : StateLaws σ) (well : st.WellFormed = true) {prior : SValuation → Prop}
    (formed : (Act.entries name len map set ty (.name count) : Act σ).formedIn st = true)
    (refers : σ.referent ty = some target) (stored : (ownedAt a.store p).isSome = true)
    (there : (ownedAt a.store q).bind Prelude.KeySet.ofOwned = some keys)
    (typed : captureTyped σ target (some .run) a.store p ((Sel.entries p keys).capture (ms ++ ss ++ [q])) = true)
    (counted : σ.typed (.int 64 false (Int.ofNat keys.keys.length)) (σ.int 64 false) = true)
    (each : ∀ v, prior v → CoversUnder σ st a v →
      (∃ t, (st.targetsOf st.nodes.length map).filter (RefTarget.selected v (evalAll σ v st)) = [t]) ∧
      referenceValid st a v map = true ∧ referenceValid st a v set = true ∧
      contentIn (evalAll σ v st) (st.canon map) = some (.ref p ms) ∧
      contentIn (evalAll σ v st) (st.canon set) = some (.ref q ss) ∧
      contentIn (evalAll σ v st) (st.canon count) = some (.owned (.int 64 false (Int.ofNat keys.keys.length)))) :
    ∃ last, ActsTaken σ st [.entries name len map set ty (.name count)] a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.perform (.entries name len map set ty (.name count))))
        ((st.perform (.entries name len map set ty (.name count))).canon name) =
          some ((Sel.entries p keys).capture (ms ++ ss ++ [q])) := by
  have new : st.fresh name = true := by
    have formed := formed
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.1.1.1.1.1.1.1.1
  refine act_named (fun x => x = some ((Sel.entries p keys).capture (ms ++ ss ++ [q]))) fun v admitted covers => ?_
  obtain ⟨⟨t, one⟩, validMap, validSet, heldMap, heldSet, extent⟩ := each v admitted covers
  have has_ : ∀ {x : String} {h : Held}, contentIn (evalAll σ v st) (st.canon x) = some h →
      st.has (st.canon x) = true := fun content => by
    obtain ⟨n, mem, called⟩ := node_of_content content
    rw [← called]
    exact has_of_mem mem
  have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
      (own : (v.supply batch).own name = some ((Sel.entries p keys).capture (ms ++ ss ++ [q]))) =>
    have later : Later st st v (v.supply batch) := .supply well fresh
    entries_taken (v := v.supply batch) laws well formed refers (t := t)
      (by rw [filter_later later (known_of_content heldMap) (has_ heldMap)]; exact one)
      (valid_later later (known_of_content heldMap) (has_ heldMap) validMap)
      (valid_later later (known_of_content heldSet) (has_ heldSet) validSet)
      (by rw [evalAll_supply v st batch fresh]; exact heldMap) (by rw [evalAll_supply v st batch fresh]; exact heldSet)
      stored there typed (by rw [evalAll_supply v st batch fresh]; exact extent) counted own
  refine ⟨⟨_, own_fresh new _, (given_ _ (own_fresh new _) (own_given v name _)).1⟩, fun batch fresh taken => ?_⟩
  refine (given_ batch fresh ?_).2
  obtain ⟨_, _, selected⟩ := taken
  obtain ⟨_, p', ms', q', ss', keys', _, readMap, readSet, readKeys, _, _, _, own, _⟩ := mapEntriesAt_parts selected
  rw [evalAll_supply v st batch fresh] at readMap readSet
  cases heldMap.symm.trans readMap
  cases heldSet.symm.trans readSet
  cases there.symm.trans readKeys
  exact own

/-! ## The length, and then the entries -/

/-- What the selection takes of the state in which both references are formed, `map` to
the map's place `p` and `set` to the set's place `q`, which holds `u` with the keys
`keys`.

- `validMap`, `validSet`, `one`: the references are valid, and the map's selects one
  target.
- `stored`: the store has a value at the map's place, also where the set has no key.
- `entries`: the store has a value of the entry type at each key.
- `runs`, `counts`, `measure`: what a read of the set's length through its reference
  takes (`place_measured`), and that the length is the number of keys. -/
structure SelectionFacts (st : State σ) (a : ArrivalAt σ) (v : SValuation) (map set : String) (ty : σ.Ty)
    (p q : Place) (u : Owned) (keys : Prelude.KeySet) : Prop where
  validMap : referenceValid st a v map = true
  validSet : referenceValid st a v set = true
  one : ∃ t, (st.targetsOf st.nodes.length map).filter (RefTarget.selected v (evalAll σ v st)) = [t]
  stored : (ownedAt a.store p).isSome = true
  entries : ∀ target, σ.referent ty = some target → ∃ el, σ.element target = some el ∧
    ∀ key ∈ keys.keys, ∃ w, ownedAt a.store (p.entry key) = some w ∧ typedHeld σ (.owned w) el = true
  runs : RunsListed σ st
  counts : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
    σ.typed (.int 64 false z) (σ.int 64 false) = true
  measure : ∃ sty, (st.tyOf (st.canon set)).bind σ.referent = some sty ∧
    ({ root := none, path := [], through := some set } : PlaceAt).Is st a v q ∧
    MeasuresAt st a v { root := none, path := [], through := some set } q u sty ∧
    σ.typed u sty = true ∧ σ.hasMeasure sty "len" = true ∧
    σ.measure sty "len" u = some (Int.ofNat keys.keys.length)

/-- The acts that end a selection: the length of the set read through its reference, and
the entries. -/
def selectionActs (name map set : String) (ty : σ.Ty) : List (Act σ) :=
  [.measureThrough (name ++ " count") set [] "len",
    .entries name (name ++ " length") map set ty (.name (name ++ " count"))]

/-- The length of the set is read and the entries selected, and the act's name stands for
the entries at the keys the store has in the set. -/
theorem selection_named (laws : StateLaws σ)
    (counted : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    (well : st.WellFormed = true) {prior : SValuation → Prop}
    (formed : st.actsFormed (selectionActs name map set ty) = true) {u : Owned}
    (got : a.store.get? q = some (.owned u)) (read : Prelude.KeySet.ofOwned u = some keys)
    (each : ∀ v, prior v → CoversUnder σ st a v →
      contentIn (evalAll σ v st) (st.canon map) = some (.ref p ms) ∧
      contentIn (evalAll σ v st) (st.canon set) = some (.ref q ss) ∧ SelectionFacts st a v map set ty p q u keys) :
    ∃ last, ActsTaken σ st (selectionActs name map set ty) a a prior last ∧
      ∀ w, last w → contentIn (evalAll σ w (st.applyAll (selectionActs name map set ty)))
        ((st.applyAll (selectionActs name map set ty)).canon name) =
          some ((Sel.entries p keys).capture (ms ++ ss ++ [q])) := by
  unfold selectionActs at formed ⊢
  have formed' := formed
  simp only [State.actsFormed, Bool.and_eq_true] at formed'
  obtain ⟨first, second, _⟩ := formed'
  have still : ∀ act ∈ [(.measureThrough (name ++ " count") set [] "len" : Act σ)], steady act = true := by
    intro act mem
    rw [List.mem_singleton] at mem
    subst mem
    rfl
  have formedFirst : st.actsFormed [(.measureThrough (name ++ " count") set [] "len" : Act σ)] = true := by
    simp only [State.actsFormed, first, Bool.and_self]
  have well' := acts_wellFormed laws well formedFirst
  by_cases some_ : ∃ v, prior v ∧ CoversUnder σ st a v
  · obtain ⟨v₀, admitted, covered⟩ := some_
    obtain ⟨_, _, facts⟩ := each v₀ admitted covered
    obtain ⟨sty, refersSet, _, _, typedSet, measured, value⟩ := facts.measure
    obtain ⟨mid, taken, names⟩ := place_measured laws facts.counts well facts.runs
      (q := { root := none, path := [], through := some set }) (name := name ++ " count") (m := "len") rfl first
      (prior := prior) got typedSet measured value fun v holds covers => by
        obtain ⟨_, _, facts⟩ := each v holds covers
        obtain ⟨sty', refers', is_, there, _⟩ := facts.measure
        cases refersSet.symm.trans refers'
        exact ⟨is_, there⟩
    obtain ⟨target, refers, view⟩ := entries_refers second
    obtain ⟨el, element, holds⟩ := facts.entries target refers
    have valid := Prelude.KeySet.ofOwned_valid read
    have small := keys_fewer valid
    have there : (ownedAt a.store q).bind Prelude.KeySet.ofOwned = some keys := by
      unfold ownedAt
      rw [got]
      exact read
    obtain ⟨last, acts, says⟩ := entries_named laws well' (prior := mid) second refers facts.stored there
      (selected_typed (p := p) (ms ++ ss ++ [q]) valid view element holds)
      (counted _ (by
        have held : (0 : Int) ≤ (keys.keys.length : Int) ∧ (keys.keys.length : Int) < (2 : Int) ^ 64 := by omega
        simp only [inRange, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        exact held)) fun w holds covers => by
        obtain ⟨v, before, covers', later⟩ := later_of_acts laws taken well formedFirst still w holds covers
        obtain ⟨heldMap, heldSet, facts⟩ := each v before covers'
        have has_ : ∀ {x : String} {h : Held}, contentIn (evalAll σ v st) (st.canon x) = some h →
            st.has (st.canon x) = true := fun content => by
          obtain ⟨n, mem, called⟩ := node_of_content content
          rw [← called]
          exact has_of_mem mem
        have kept : ∀ {x : String} {h : Held}, contentIn (evalAll σ v st) (st.canon x) = some h →
            contentIn (evalAll σ w (st.applyAll [.measureThrough (name ++ " count") set [] "len"]))
              ((st.applyAll [.measureThrough (name ++ " count") set [] "len"]).canon x) = some h := fun content => by
          rw [later.names _ (known_of_content content), later.content (has_ content)]
          exact content
        obtain ⟨t, one⟩ := facts.one
        exact ⟨⟨t, (filter_later later (known_of_content heldMap) (has_ heldMap)).trans one⟩,
          valid_later later (known_of_content heldMap) (has_ heldMap) facts.validMap,
          valid_later later (known_of_content heldSet) (has_ heldSet) facts.validSet, kept heldMap, kept heldSet,
          names w holds⟩
    exact ⟨last, taken.append acts, says⟩
  · obtain ⟨mid, taken, _⟩ := act_named (name := name ++ " count") (a := a) (prior := prior) (fun _ => True)
      (act := .measureThrough (name ++ " count") set [] "len") fun v holds covers => absurd ⟨v, holds, covers⟩ some_
    obtain ⟨last, acts, says⟩ := act_named (name := name) (a := a) (prior := mid)
      (st := st.perform (.measureThrough (name ++ " count") set [] "len"))
      (act := .entries name (name ++ " length") map set ty (.name (name ++ " count")))
      (fun x => x = some ((Sel.entries p keys).capture (ms ++ ss ++ [q])))
      fun w holds covers => absurd (acts_back taken ⟨w, holds, covers⟩).1 some_
    exact ⟨last, taken.append acts, says⟩

end State

end FormsProof

end Kernel
