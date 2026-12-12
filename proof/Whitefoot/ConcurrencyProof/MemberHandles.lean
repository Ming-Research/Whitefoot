import Whitefoot.ConcurrencyLemmas

/-! # Frozen accesses at a member position

A selection alone can outlast a frozen value. A concrete read, however,
has earlier handle reads in the same row. Following these reads gives
a counted handle on the actual side at each link of the selection.
-/

namespace Kernel

private theorem handlesOfPart {ps : Parts} {i : Nat} {v : Owned}
    (found : ps.get? i = some (some v)) : v.handles ⊆ ps.handles := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> simp [Parts.get?] at found
    subst v
    exact fun _ h => List.mem_append_left _ h
  | succ i ih =>
    cases ps with
    | nil => cases found
    | vacant rest => exact ih (ps := rest) found
    | full _ rest => exact fun _ h => List.mem_append_right _ (ih (ps := rest) found h)

private theorem handlesOfPath {v w : Owned} {path : Path} (found : v.at? path = some w) :
    w.handles ⊆ v.handles := by
  induction path generalizing v with
  | nil =>
    have eq : v = w := Option.some.inj found
    subst w
    exact fun _ h => h
  | cons i rest ih =>
    cases v with
    | agg heap tag ps =>
      simp only [Owned.at?] at found
      split at found
      · rename_i child part
        exact fun _ h => handlesOfPart part (ih (v := child) found h)
      · cases found
    | _ => cases found

private theorem storedHandle {s : Store} {p : Place} {h : Held} {o : ObjId}
    (get : s.get? p = some h) (has : o ∈ h.handleList) :
    ∃ x ∈ s.roots, o ∈ x.2.handleList := by
  have fromRoot : ∃ v, s.root? p.root = some v ∧ o ∈ v.handleList := by
    cases path : p.path with
    | nil => exact ⟨h, by simpa [Store.get?, path] using get, has⟩
    | cons i rest =>
      cases root : s.root? p.root with
      | none => simp [Store.get?, path, root] at get
      | some v =>
        refine ⟨v, rfl, ?_⟩
        cases v with
        | owned value =>
          simp only [Store.get?, path, root] at get
          obtain ⟨w, found, rfl⟩ := Option.map_eq_some_iff.mp get
          exact handlesOfPath found has
        | _ => simp [Store.get?, path, root] at get
  obtain ⟨v, lookup, mem⟩ := fromRoot
  unfold Store.root? at lookup
  obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp lookup
  exact ⟨x, List.mem_of_find?_eq_some found, mem⟩

/-- The lifetime conclusion of object protection for a concrete handle read. -/
theorem FrozenRetained.of_handle {P : Type} {m n : Machine P} {o : ObjId}
    (actual : ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles)
    (solo : n.liveRoot o (.frozen o) = true) : FrozenRetained m n o := by
  obtain ⟨ob, found, live, _⟩ := actual
  simp only [FrozenRetained, found]
  refine ⟨live, ?_⟩
  unfold Machine.liveRoot at solo
  cases h : n.obj? o with
  | none => simp [h] at solo
  | some other =>
    change other.live = true
    cases live : other.live <;> simp [h, live] at solo ⊢

namespace MemberPosition

variable {C P Q : Type} [Code C P] {c : C} {env : Env}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
  {m start n : Machine P} {y : StrandId} {k : MemberKey} {st t : Strand P}
  {f : Frame P} {o : ObjId}

/-- Only the sources of the selection need protection. Each can be a
subvalue, including a field of an intermediate frozen object. -/
theorem selectedHandle (pos : MemberPosition c env m y k st start n)
    (facts : MemberFacts c env J V den T m) (here : n.strand? y = some t)
    {reads prior : List Access} {words : List Place}
    (sources : HandleSources n t f reads words) (earlier : prior ⊆ reads)
    (outside : ∀ p, ReadIn prior p → OutsidePreserves c env start m y p)
    (selected : SelectsHandle n.store t f (ReadIn prior) o) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles := by
  obtain ⟨u, lookup, control, agree⟩ := pos.control
  have same : u = t := Option.some.inj (lookup.symm.trans here)
  subst u
  obtain ⟨_, _, _, _, _, _, _, _, member, _⟩ := control
  have pass : PassesThrough c env m m := ⟨facts.reached, .refl _⟩
  have resources := facts.resources m pass st (List.mem_of_find?_eq_some pos.strand) member
  have transfer : ∀ {p h obj}, ReadIn prior p → MemberRetained m n t p →
      n.store.get? p = some h → obj ∈ h.handleList →
      ∃ ob, m.obj? obj = some ob ∧ ob.live = true ∧ 0 < ob.handles := by
    intro p h obj read kept get has
    have eq := (agree p kept (outside p read)).2 p (by simp [Place.covers, List.isPrefixOf_iff_prefix])
    obtain ⟨x, stored, holds⟩ := storedHandle (eq.trans get) has
    obtain ⟨ob, found, live⟩ := resources.1 x stored obj holds
    refine ⟨ob, found, live, ?_⟩
    have count : 0 < (m.store.roots.flatMap fun r => r.2.handleList).count obj :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨x, stored, holds⟩)
    rw [facts.faithful.counted m pass obj ob found live]
    unfold handlesHeld
    omega
  induction selected with
  | selected read _ get has root =>
    refine transfer read ?_ get has
    rcases root with ⟨a, name, binding⟩ | ⟨obj, state, held⟩
    · simp [MemberRetained, MemberStorage, binding]
    · simp [MemberRetained, MemberStorage, state, held]
  | @frozen obj p h o _ read root get has ih =>
    have mem : ReadIn reads p := earlier read
    obtain ⟨before, rest, splitAt⟩ := List.append_of_mem mem
    have source := sources.1 before _ rest splitAt
    change HandleSource n t f before p at source
    simp only [HandleSource, root] at source
    refine transfer read ?_ get has
    simpa only [MemberRetained, root] using FrozenRetained.of_handle ih source.2

/-- The frozen accesses in the isolated row have the agreement required
by `MemberNeeds`. Only reads before this access can justify it. -/
theorem frozenAccess (pos : MemberPosition c env m y k st start n)
    (facts : MemberFacts c env J V den T m) (here : n.strand? y = some t)
    {reads : List Access} {words : List Place} (sources : HandleSources n t f reads words)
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
  have actual := pos.selectedHandle facts here sources earlier
    (fun p read => outside p (earlier read)) source.1
  obtain ⟨u, _, _, agree⟩ := pos.control
  refine agree _ ?_ safe
  simpa only [MemberRetained, root] using FrozenRetained.of_handle actual source.2

/-- A share selects its argument through the full list of row reads. -/
theorem shareSource (pos : MemberPosition c env m y k st start n)
    (facts : MemberFacts c env J V den T m) (here : n.strand? y = some t)
    {evs : List RowEvent} {dest : Place} {next : P}
    (row : RowSources env n t f evs (.share o dest next))
    (outside : ∀ p, ReadIn (RowEvent.accesses evs) p → OutsidePreserves c env start m y p) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles :=
  pos.selectedHandle (prior := RowEvent.accesses evs) facts here row.2.2.1
    (fun _ h => h) outside row.2.2.2.1

end MemberPosition
end Kernel
