module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.RelProofs
public import Whitefoot.Sparse

/-! # Frozen accesses at a member position

A selection alone can outlast a frozen value. A concrete read, however,
has earlier handle reads in the same row. Following these reads gives
a counted handle on the actual side at each link of the selection.
-/

@[expose] public section


namespace Kernel

private theorem part_handles {ps : Parts} {i : Nat} {v : Owned} {o : ObjId}
    (get : ps.get? i = some (some v)) (has : o ∈ v.handles) : o ∈ ps.handles := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> simp [Parts.get?] at get
    subst v
    exact List.mem_append_left _ has
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.get?] at get
    | vacant r => exact ih (ps := r) get
    | full w r => exact List.mem_append_right _ (ih (ps := r) get)

/-- A handle inside a part of a value is one of the value's. -/
theorem path_handles {v h : Owned} {l : Path} {o : ObjId}
    (get : v.at? l = some h) (has : o ∈ h.handles) : o ∈ v.handles := by
  induction l generalizing v with
  | nil => simp [Owned.at?] at get; exact get.symm ▸ has
  | cons i l ih =>
    cases v <;> simp only [Owned.at?] at get <;> try contradiction
    case keyed s =>
      split at get <;> try contradiction
      rename_i a ha
      exact Sparse.get_mem s i ha (ih get)
    split at get <;> try contradiction
    rename_i a ha
    exact part_handles ha (ih get)

/-- A handle read from a field is present under the same root in the store. -/
theorem Store.handleAtRoot {store : Store} {p : Place} {h : Held} {o : ObjId}
    (get : store.get? p = some h) (has : o ∈ h.handleList) :
    ∃ w, (p.root, w) ∈ store.roots ∧ o ∈ w.handleList := by
  cases h with
  | ref | range => simp [Held.handleList] at has
  | owned v =>
    obtain ⟨w, root, atPath⟩ := rel_get?_owned get
    unfold Store.root? at root
    obtain ⟨entry, found, val⟩ := rel_map_some root
    have key : entry.1 = p.root := by simpa using List.find?_some found
    refine ⟨.owned w, ?_, path_handles atPath has⟩
    rw [← key, ← val]
    exact List.mem_of_find?_eq_some found

/-- The lifetime conclusion of object protection for a concrete handle read,
of a frozen value or a word. -/
theorem ObjectRetained.of_handle {P : Type} {m n : Machine P} {o : ObjId}
    (actual : ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles)
    (solo : n.liveAt o = true) : ObjectRetained m n o := by
  obtain ⟨ob, found, live, _⟩ := actual
  simp only [ObjectRetained, found]
  refine ⟨live, ?_⟩
  unfold Machine.liveAt at solo
  cases h : n.obj? o with
  | none => simp [h] at solo
  | some other =>
    change other.live = true
    cases live : other.live <;> simp [h, live] at solo ⊢

namespace MemberPosition

variable {C P Q : Type} [Code C P] {c : C} {env : Env}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}
  {m start n : Machine P} {y : StrandId} {k : MemberKey} {st t : Strand P}
  {f : Frame P} {o : ObjId}

/-- Count the handle at the agreed occurrence, even if the member
inherited the reference without reading the holder in this row. -/
theorem handleOfAgreement (pos : MemberPosition c env m y k st start n)
    (facts : MemberFacts c env J V den T m) {p : Place} {h : Held} {obj : ObjId}
    (same : PlaceAgrees m.store n.store p) (get : n.store.get? p = some h)
    (has : obj ∈ h.handleList) :
    ∃ ob, m.obj? obj = some ob ∧ ob.live = true ∧ 0 < ob.handles := by
  obtain ⟨_, _, control, _⟩ := pos.control
  obtain ⟨_, _, _, _, _, _, _, _, member, _⟩ := control
  have pass : PassesThrough c env m m := ⟨facts.reached, .refl _⟩
  have resources := facts.resources m pass st (List.mem_of_find?_eq_some pos.strand) member
  have eq := same.2 p (by simp [Place.covers, List.isPrefixOf_iff_prefix])
  obtain ⟨w, stored, holds⟩ := Store.handleAtRoot (eq.trans get) has
  obtain ⟨ob, found, live⟩ := resources.1 (p.root, w) stored obj holds
  refine ⟨ob, found, live, ?_⟩
  have count : 0 < (m.store.roots.flatMap fun r => r.2.handleList).count obj :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(p.root, w), stored, holds⟩)
  rw [facts.faithful.counted m pass obj ob found live]
  unfold handlesHeld
  omega

/-- Ordinary agreement starts the induction. For a frozen field the
preceding read, or the route that keeps the value it lies in, supplies actual
liveness before protection is needed. -/
theorem selectedHandleOfReads (pos : MemberPosition c env m y k st start n)
    (facts : MemberFacts c env J V den T m) (here : n.strand? y = some t) {kept : ObjId → Prop}
    {reads prior : List Access} {words : List Place}
    (sources : HandleSources kept n t f reads words) (earlier : prior ⊆ reads)
    (borrowed : ∀ i, kept i → ∃ ob, m.obj? i = some ob ∧ ob.live = true ∧ 0 < ob.handles)
    (ordinary : ∀ p, ReadIn prior p → MemberStorage n t p → OrdinaryRoot p.root →
      PlaceAgrees m.store n.store p)
    (frozen : ∀ p, ReadIn prior p → ∀ i, p.root = .frozen i →
      n.liveAt i = true → (m.obj? i).map Obj.live = some true →
      OutsidePreserves c env start m y p)
    (selected : SelectsHandle kept n.store t f (ReadIn prior) o) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles := by
  obtain ⟨u, lookup, _, agree⟩ := pos.control
  have same : u = t := Option.some.inj (lookup.symm.trans here)
  subst u
  have through {p : Place} {h : Held} {i j : ObjId} (read : ReadIn prior p) (root : p.root = .frozen i)
      (get : n.store.get? p = some h) (has : j ∈ h.handleList)
      (outer : ∃ ob, m.obj? i = some ob ∧ ob.live = true ∧ 0 < ob.handles) :
      ∃ ob, m.obj? j = some ob ∧ ob.live = true ∧ 0 < ob.handles := by
    have mem : ReadIn reads p := earlier read
    obtain ⟨before, rest, splitAt⟩ := List.append_of_mem mem
    have source := sources.1 before _ rest splitAt
    change HandleSource kept n t f before p at source
    have solo := Machine.liveAt_of_root (source.live (.inl root))
    have live : (m.obj? i).map Obj.live = some true := by
      obtain ⟨ob, lookup, alive, _⟩ := outer
      simp [lookup, alive]
    refine pos.handleOfAgreement facts (agree p ?_ (frozen p read i root solo live)) get has
    simpa only [MemberRetained, root] using ObjectRetained.of_handle outer solo
  induction selected with
  | @selected p h obj read _ get has root =>
    have base : OrdinaryRoot p.root ∧ MemberStorage n t p := by
      rcases root with ⟨a, name, hr⟩ | ⟨i, hr, held⟩
      · simp [OrdinaryRoot, MemberStorage, hr]
      · simp [OrdinaryRoot, MemberStorage, hr, held]
    exact pos.handleOfAgreement facts (ordinary p read base.2 base.1) get has
  | frozen _ read root get has ih => exact through read root get has ih
  | field here read root get has => exact through read root get has (borrowed _ here)

/-- Only the sources of the selection need protection. Each can be a
subvalue, including a field of an intermediate frozen object. -/
theorem selectedHandle (pos : MemberPosition c env m y k st start n)
    (facts : MemberFacts c env J V den T m) (here : n.strand? y = some t) {kept : ObjId → Prop}
    {reads prior : List Access} {words : List Place}
    (sources : HandleSources kept n t f reads words) (earlier : prior ⊆ reads)
    (borrowed : ∀ i, kept i → ∃ ob, m.obj? i = some ob ∧ ob.live = true ∧ 0 < ob.handles)
    (outside : ∀ p, ReadIn prior p → OutsidePreserves c env start m y p)
    (selected : SelectsHandle kept n.store t f (ReadIn prior) o) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles := by
  refine pos.selectedHandleOfReads facts here sources earlier borrowed ?_ (fun p read _ _ _ _ =>
    outside p read) selected
  intro p read storage kind
  obtain ⟨u, lookup, _, agree⟩ := pos.control
  have same : u = t := Option.some.inj (lookup.symm.trans here)
  subst u
  refine agree p ?_ (outside p read)
  unfold MemberRetained
  cases root : p.root with
  | frozen i => rw [root] at kind; exact False.elim kind
  | word i => rw [root] at kind; exact False.elim kind
  | _ => exact storage

/-- The frozen accesses in the isolated row have the agreement required
by `MemberNeeds`. Only reads before this access can justify it. -/
theorem frozenAccess (pos : MemberPosition c env m y k st start n)
    (facts : MemberFacts c env J V den T m) (here : n.strand? y = some t) {kept : ObjId → Prop}
    {reads : List Access} {words : List Place} (sources : HandleSources kept n t f reads words)
    (borrowed : ∀ i, kept i → ∃ ob, m.obj? i = some ob ∧ ob.live = true ∧ 0 < ob.handles)
    (outside : ∀ p, ReadIn reads p → OutsidePreserves c env start m y p)
    {a : Access} (mem : a ∈ reads) (root : a.place.root = .frozen o)
    (safe : OutsidePreserves c env start m y a.place) :
    PlaceAgrees m.store n.store a.place := by
  obtain ⟨prior, rest, splitAt⟩ := List.append_of_mem mem
  have earlier : prior ⊆ reads := by
    rw [splitAt]
    exact fun _ h => List.mem_append_left _ h
  have source := sources.1 prior a rest splitAt
  simp only [HandleSource, root] at source
  have actual := source.1.elim (pos.selectedHandle facts here sources earlier borrowed
    (fun p read => outside p (earlier read))) (borrowed o)
  obtain ⟨u, _, _, agree⟩ := pos.control
  refine agree _ ?_ safe
  simpa only [MemberRetained, root] using ObjectRetained.of_handle actual (Machine.liveAt_of_root source.2)

/-- A share selects its argument through the full list of row reads. -/
theorem shareSource (pos : MemberPosition c env m y k st start n)
    (facts : MemberFacts c env J V den T m) (here : n.strand? y = some t)
    {evs : List RowEvent} {dest : Place} {next : P}
    (row : RowSources env n t f evs (.share o dest next))
    (borrowed : ∀ i, FrozenBorrow.Order.Keeps n t.id i →
      ∃ ob, m.obj? i = some ob ∧ ob.live = true ∧ 0 < ob.handles)
    (outside : ∀ p, ReadIn (RowEvent.accesses evs) p → OutsidePreserves c env start m y p) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles :=
  pos.selectedHandle (prior := RowEvent.accesses evs) facts here row.2.2.1
    (fun _ h => h) borrowed outside row.2.2.2.1

end MemberPosition
end Kernel
