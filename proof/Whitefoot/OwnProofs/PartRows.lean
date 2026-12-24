import Whitefoot.OwnProofs.FirstAccess
import Whitefoot.OwnProofs.RowPart

/-!
# Two whole rows none of whose cuts is stuck (part L4)

`RowPart.first_at_boundary` takes what the store holds after a row's earlier
events as given (`PartBoundariesHold`). Here two shapes of row are proved from
start to end with nothing given, for every realized program: an initialization
with literals and an event of one access after it (`literal_init_goes`), and a
selection that takes a whole binding, binds one of its fields, and an event of
one access after it (`selection_goes`). What the second access of the first
row, or the third of the second, finds is derived from what the row did: which
value the node says each write stored (`nodeWriteAt`), and for a selection
that the value taken is of the arm's variant (`variantsHeldTo`). No hypothesis
says that a place exists, holds a value or fits its type after a write.
-/

namespace Kernel

theorem RowPrefix.last {P : Type} {r : StrandReach} {start row : Row P} {initial s : Store} {acc : List RowEvent}
    (path : RowPrefix r start initial row s acc) (some_ : 0 < (RowEvent.accesses acc).length) :
    ∃ row' s' acc' a added, RowPrefix r start initial row' s' acc' ∧ RowAdvance r row' s' a added row s ∧
      acc = acc' ++ added := by
  cases path with
  | entry => simp [RowEvent.accesses] at some_
  | step before move => exact ⟨_, _, _, _, _, before, move, rfl⟩

/-- An access the row made is the one it attempted, and a write that is no
claim leaves the value attempted. -/
theorem RowAdvance.attempted {P : Type} {r : StrandReach} {row next : Row P} {s t : Store} {a : Access}
    {added : List RowEvent} (move : RowAdvance r row s a added next t) :
    ∃ value, row.attempt r = .access a value ∧
      (a.kind = .write → a.claim = false → ∃ v, value = some v ∧ s.put a.place (some v) = some t) := by
  cases move with
  | read ha hd hg =>
    subst ha
    exact ⟨none, rfl, fun k => by simp at k⟩
  | consume ha hd hg hp =>
    subst ha
    exact ⟨none, rfl, fun k => by simp at k⟩
  | write ha hd hp =>
    subst ha
    exact ⟨some _, rfl, fun _ _ => ⟨_, rfl, hp⟩⟩
  | claim ha hd hg hu hp =>
    subst ha
    exact ⟨none, rfl, fun _ c => by simp at c⟩

namespace PartRows

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : KeyWidths} {c : Ctx Ty} {a : AState Ty}

/-- A write ends references and forms none. -/
theorem write_restricts (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    FirstEvent.Restricts a (writeEffect c a p) := by
  unfold writeEffect
  apply FirstEvent.Restricts.recordWrite
  split
  · exact .refl a
  · exact Joins.fold_inv (FirstEvent.Restricts a) (.refl a) fun _ h _ _ => h.invalidate _ _ _

omit [DecidableEq Ty] in
/-- The values of operands that make no access are those of its literals. -/
theorem literal_values {before : Nat → Option Store} {accs : List Access} : ∀ (ls : List (Leaf Ty)) (n : Nat),
    ls.flatMap (leafAccesses kw c a) = [] →
    (leafValues kw c a before accs n ls).length = ls.length ∧
      ∀ (i : Nat) (l : Leaf Ty), ls[i]? = some l →
        ∃ v, l = .lit v ∧ (leafValues kw c a before accs n ls)[i]? = some (some (Held.owned v))
  | [], _, _ => ⟨rfl, fun i l h => by simp at h⟩
  | l :: ls, n, quiet => by
    rw [List.flatMap_cons] at quiet
    obtain ⟨one, rest⟩ := List.append_eq_nil_iff.mp quiet
    obtain ⟨v, rfl⟩ := FirstAccess.leaf_quiet one
    obtain ⟨len, each⟩ := literal_values (before := before) (accs := accs) ls
      (n + (leafAccesses kw c a (.lit v)).length) rest
    refine ⟨by simp only [leafValues, List.length_cons, len], fun i l h => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj h
      exact ⟨v, rfl, rfl⟩
    | succ i => exact each i l (by simpa using h)

/-- A selection that takes a whole binding and binds one field makes two
accesses. -/
theorem select_accesses (kw : KeyWidths) (c : Ctx Ty) (a : AState Ty) (k : Nat) (y : String) (v : Nat) (x : String) (i : Nat) :
    evAccesses kw c a k (.select (.use (wholeOf y) .move) v [(x, i)] []) =
      [⟨.consume, [bindingLoc y], false, some (wholeOf y), none⟩, ⟨.write, [bindingLoc x], false, none, none⟩] := by
  simp [evAccesses, leafAccesses, resolveAccesses, holderOf, writtenSteps, wholeOf, resolve, bindingLoc,
    Leaf.consumes]

end Static

end PartRows

namespace RowPart

open FirstAccess PartRows

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowPart C P Ty)

/-- The row's last access before the cut, with the node's access it realized
and what a write among them left. -/
theorem last (some_ : 0 < d.made) : ∃ (row : Row P) (s : Store) (acc : List RowEvent)
    (_ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc)
    (a : Access) (added : List RowEvent) (sa : SAccess Ty),
    RowEvent.accesses d.events = RowEvent.accesses acc ++ [a] ∧
    RowAdvance d.st.reach row s a added d.row d.store ∧
    (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses acc).length]? = some sa ∧
    (∀ x, sa.locs = [bindingLoc x] → a.place = Place.binding d.f.act x) ∧
    (sa.kind = .write → ∃ v, s.put a.place (some v) = some d.store ∧
      (nodeWriteAt d.widths d.context (rowStoreBefore d.R.code d.m d.st d.f) (RowEvent.accesses acc) 0 0 d.input
        d.node.evs (RowEvent.accesses acc).length).any (·.stores d.R.tc v) = true) := by
  obtain ⟨row, s, acc, a, added, path, move, split⟩ := d.path.last some_
  obtain ⟨value, starts, wrote⟩ := move.attempted
  obtain ⟨plain, sa, index, matched, _, stores⟩ := (d.cut path).next starts
  refine ⟨row, s, acc, path, a, added, sa, ?_, move, index, fun x locs => at_binding matched locs, fun wr => ?_⟩
  · rw [split, RowEvent.accesses_append, move.one_access]
  · have kind : a.kind = sa.kind := by
      have h := matched
      simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1.1
    obtain ⟨v, rfl, put⟩ := wrote (kind.trans wr) plain
    rw [Option.all_some] at stores
    exact ⟨v, put, stores⟩

/-- A cut that has made no access is the row's start. -/
theorem at_start {row : Row P} {s : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc)
    (none_ : (RowEvent.accesses acc).length = 0) : s = d.m.store :=
  (RowPrefix.same_cut d.f.point path .entry none_).1

/-- A row past its node's last access goes on. -/
theorem ended (all : (nodeAccesses d.widths d.context d.input d.node.evs).length ≤ d.made) :
    d.row.StartsDefined d.st.reach d.store := by
  cases starts : d.row.attempt d.st.reach with
  | finish => simp only [Row.StartsDefined, starts]
  | outside why => simpa only [Row.StartsDefined, starts] using d.outside starts
  | access a value =>
    obtain ⟨_, sa, index, _⟩ := d.next starts
    rw [List.getElem?_eq_none all] at index
    cases index

/-- A node of more than one event is no transfer's. -/
theorem ordinary {e e' : Ev Ty} {post : List (Ev Ty)} (form : d.node.evs = e :: e' :: post) :
    d.node.transfers = false := by
  cases kind : d.node.transfers with
  | false => rfl
  | true =>
    have one := SelfTransfer.singleton d.reached.1.2.2.2.1 d.body d.atNode d.formed kind
    rw [form] at one
    cases one

theorem start_live : liveFit d.R.tc d.m.store d.b d.f.act [] d.input = true := by
  have h := d.agrees
  unfold frameAgrees fitsIn at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem live_nodup : d.input.live.Nodup := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have hj := (List.getElem?_eq_some_iff.mp d.atNode).1
  have hi := Realized.ins_of_stateAt d.body d.state
  rw [(pass.atNode hj).before] at hi
  have good : Joins.Good (fun _ => True) d.input :=
    Option.some.inj (Option.some.inj hi) ▸ (pass.goodAt hj).1
  exact good.liveNodup

/-- The store after a node's first event readies the next, where the event's
accesses changed own-mode bindings alone, each of which the event writes or
moves, and left in each it writes a value of its type's shape. -/
theorem ready_after {e : Ev Ty} {rest : List (Ev Ty)} (transfers : transfersFollowTailCalls d.R.prog = true)
    (ordinary : d.node.transfers = false) (form : d.node.evs = e :: rest) (names : List String)
    (kept : ∀ R, (∀ n ∈ names, R ≠ .binding d.f.act n) → d.store.root? R = d.m.store.root? R)
    (changed : ∀ n ∈ names, d.b.isOwn n = true ∧
      (n ∈ e.valueWrites ∨ ∃ p, Leaf.use p .move ∈ e.operands ∧ ownRoot d.context p = some n))
    (valid : ∀ n, FirstEvent.Valid (evStep d.context d.input e).1.holders n → FirstEvent.Valid d.input.holders n)
    (new : ∀ n ∈ e.valueWrites, ∀ t, d.b.decl? n = some (t, .own) →
      holdsFitExcept d.R.tc d.store t (Place.binding d.f.act n) [] = true) : d.Ready (d.after [e]) where
  active := d.active transfers
  own := (d.inv ordinary (pre := [e]) ⟨rest, form.symm⟩).own
  live := by
    unfold liveFit
    refine List.all_eq_true.mpr fun n hn => ?_
    cases decl : d.b.decl? n with
    | none => rfl
    | some tm =>
      obtain ⟨t, mode⟩ := tm
      cases mode with
      | ref => rfl
      | own =>
        have clean : (evStep d.context d.input e).2 = [] := d.clean (pre := []) (post := rest) form
        rcases (Occupancy.live_after_event d.context d.input d.live_nodup e clean).2 n hn with wrote | ⟨old, still⟩
        · exact new n wrote t decl
        · by_cases mem : n ∈ names
          · rcases (changed n mem).2 with wrote | ⟨p, moved, root⟩
            · exact new n wrote t decl
            · exact absurd root (still p moved)
          · refine FitEdit.fit_of_same (RowTail.get_congr (kept _ fun k hk eq => mem ?_)) (live_fit d.start_live old decl)
            exact (Root.binding.inj eq).2 ▸ hk
  held := fun n ok => by
    have before := valid n ok
    obtain ⟨v, root⟩ := d.holder_at_start before
    rw [kept (.binding d.f.act n) fun k hk eq => ?_, root]
    · rfl
    · obtain rfl : n = k := (Root.binding.inj eq).2
      obtain ⟨g, found, _⟩ := before
      have ref := (d.inv ordinary (pre := []) (List.nil_prefix)).declared g (List.mem_of_find?_eq_some found)
      have name : g.name = n := by simpa using List.find?_some found
      rw [name] at ref
      have own := (changed n hk).1
      obtain ⟨t, decl⟩ := own_decl own
      have ref' : d.b.isRef n = true := ref
      simp [Body.isRef, decl] at ref'

/-! ## An initialization with literals, and an event after it -/

/-- What an initialization with literals leaves readies the event after it. -/
theorem ready_after_init {x : String} {src : Src Ty} {rest : List (Ev Ty)}
    (transfers : transfersFollowTailCalls d.R.prog = true) (ordinary : d.node.transfers = false)
    (form : d.node.evs = .init x src :: rest) (quiet : src.leaves.flatMap (leafAccesses d.widths d.context d.input) = [])
    (one : d.made = 1) : d.Ready (d.after [.init x src]) := by
  have mem : Ev.init x src ∈ d.node.evs := by rw [form]; exact List.mem_cons_self
  have accesses : ∀ k, evAccesses d.widths d.context d.input k (.init x src) = [⟨.write, [bindingLoc x], false, none, none⟩] := by
    intro k
    simp only [evAccesses, quiet, List.nil_append]
  obtain ⟨row, s, acc, path, a, added, sa, records, move, index, place, wrote⟩ := d.last (by omega)
  have none_ : (RowEvent.accesses acc).length = 0 := by
    have h : (RowEvent.accesses d.events).length = 1 := one
    rw [records, List.length_append, List.length_singleton] at h
    omega
  have first := d.at_start path none_
  have empty : RowEvent.accesses acc = [] := List.length_eq_zero_iff.mp none_
  rw [none_, form] at index
  simp only [nodeAccesses, nodeAccessesFrom, accesses, List.singleton_append, List.getElem?_cons_zero,
    Option.some.injEq] at index
  subst index
  have there := place x rfl
  obtain ⟨v, put, stores⟩ := wrote rfl
  rw [form, empty] at stores
  simp only [nodeWriteAt, accesses, List.length_nil, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
    writeEntryAt, evWrites, beq_self_eq_true, List.head?_cons, Option.any_some, Written.stores, Written.leaves] at stores
  rw [there] at put
  have holds := StateProof.get?_put_self put
  refine d.ready_after transfers ordinary form [x] (fun R other => ?_) (fun n hn => ?_) ?_ (fun n hn t decl => ?_)
  · rw [RowTail.advance_root move R fun _ eq => ?_, first]
    exact other x (List.mem_singleton_self x) (by rw [← eq, there]; rfl)
  · obtain rfl := List.mem_singleton.mp hn
    refine ⟨?_, .inl (List.mem_singleton_self _)⟩
    exact ((RowOwners.node_facts d.reached.1 d.body d.atNode d.state ordinary).2 _ mem).values _
      (List.mem_singleton_self _)
  · have step := (FirstEvent.leaves d.context d.input src.leaves).1.trans
      (write_restricts d.context (useLeaves d.context d.input src.leaves).1 (wholeOf x))
    exact fun n ok => step.valid n ok
  · obtain rfl := List.mem_singleton.mp hn
    have typed : srcTyped d.R.tc d.b t src = true := by
      have h := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) mem).1
      simp only [evTyped, decl] at h
      exact h
    obtain ⟨len, each⟩ := literal_values (before := rowStoreBefore d.R.code d.m d.st d.f) (accs := []) src.leaves 0 quiet
    obtain ⟨w, m, rfl, fit⟩ := FitEdit.source_fit typed stores len
      (fun i u h hl hv => by
        obtain ⟨u', eq, value⟩ := each i _ hl
        cases eq
        exact Option.some.inj (hv.symm.trans value))
      (fun i l h u hl hv ty => by
        obtain ⟨u', rfl, value⟩ := each i _ hl
        cases Option.some.inj (hv.symm.trans value)
        exact ⟨u', _, rfl, ty⟩)
    exact FitEdit.fit_of_get holds fit

/-- A row of an initialization with literals and an event of one access goes
on at each of its cuts. -/
theorem literal_init_goes {x : String} {src : Src Ty} {e : Ev Ty}
    (transfers : transfersFollowTailCalls d.R.prog = true)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) (form : d.node.evs = [.init x src, e])
    (quiet : src.leaves.flatMap (leafAccesses d.widths d.context d.input) = [])
    (single : (evAccesses d.widths d.context (d.after [.init x src]) 1 e).length = 1) :
    d.row.StartsDefined d.st.reach d.store := by
  have ordinary := d.ordinary form
  have first : nodeAccesses d.widths d.context d.input [.init x src] = [⟨.write, [bindingLoc x], false, none, none⟩] := by
    simp only [nodeAccesses, nodeAccessesFrom, evAccesses, quiet, List.nil_append, List.append_nil]
  rcases (by omega : d.made = 0 ∨ d.made = 1 ∨ 2 ≤ d.made) with none_ | one | more
  · exact d.start_defined transfers named none_
  · refine first_defined named (pre := [.init x src]) (post := []) form ⟨⟨[e], form.symm⟩, by rw [first, one]; rfl⟩ ?_ ?_
      (d.ready_after_init transfers ordinary form quiet one)
    · unfold Node.transfers at ordinary
      simpa using List.any_eq_false.mp ordinary e (by rw [form]; simp)
    · intro none_
      rw [show evAccesses d.widths d.context (d.after [.init x src]) 1 e = [] from none_] at single
      cases single
  · refine d.ended ?_
    have all : (nodeAccesses d.widths d.context d.input d.node.evs).length = 1 + 1 := by
      rw [form, show [Ev.init x src, e] = [.init x src] ++ [e] from rfl]
      unfold nodeAccesses at first ⊢
      rw [nodeAccessesFrom_append, first, List.length_append]
      simp only [nodeAccessesFrom, List.append_nil, List.length_singleton]
      exact congrArg (1 + ·) single
    omega

/-! ## A selection that takes a binding, and an event after it -/

/-- What a selection leaves that took a whole binding and bound one field
readies the event after it. -/
theorem ready_after_select {y x : String} {v i : Nat} {rest : List (Ev Ty)}
    (transfers : transfersFollowTailCalls d.R.prog = true) (ordinary : d.node.transfers = false)
    (form : d.node.evs = .select (.use (wholeOf y) .move) v [(x, i)] [] :: rest) (two : d.made = 2) :
    d.Ready (d.after [.select (.use (wholeOf y) .move) v [(x, i)] []]) := by
  have mem : Ev.select (.use (wholeOf y) .move) v [(x, i)] [] ∈ d.node.evs := by
    rw [form]; exact List.mem_cons_self
  have clean : (evStep d.context d.input (.select (.use (wholeOf y) .move) v [(x, i)] [])).2 = [] :=
    d.clean (pre := []) (post := rest) form
  obtain ⟨taken, shape⟩ := RowEditEvents.select_shape _ _ _ _ _ _ clean
  have used : Used d.context d.input (.use (wholeOf y) .move) :=
    ((leaf_used (d.input, []) (.use (wholeOf y) .move)).2 (by simpa [FirstEvent.leafStep] using taken)).2
  have own : d.context.body.isOwn y = true := by
    cases h : d.context.body.isOwn y with
    | true => rfl
    | false =>
      have := used.2.2 rfl
      simp [consumeRejection, ownRoot, wholeOf, h] at this
  have root : ownRoot d.context (wholeOf y) = some y := by simp [ownRoot, wholeOf, own]
  obtain ⟨T, declY⟩ := own_decl own
  have liveY : y ∈ d.input.live := used.1.2 y root
  -- The two accesses.
  obtain ⟨row₁, s₁, acc₁, path₁, a₂, added₂, sa₂, records₂, move₂, index₂, place₂, wrote₂⟩ := d.last (by omega)
  have count₁ : (RowEvent.accesses acc₁).length = 1 := by
    have h : (RowEvent.accesses d.events).length = 2 := two
    rw [records₂, List.length_append, List.length_singleton] at h
    omega
  obtain ⟨row₀, s₀, acc₀, path₀, a₁, added₁, sa₁, records₁, move₁, index₁, place₁, _⟩ :=
    (d.cut path₁).last (show 0 < (RowEvent.accesses acc₁).length by omega)
  have records₁ : RowEvent.accesses acc₁ = RowEvent.accesses acc₀ ++ [a₁] := records₁
  have move₁ : RowAdvance d.st.reach row₀ s₀ a₁ added₁ row₁ s₁ := move₁
  have index₁ : (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses acc₀).length]? = some sa₁ := index₁
  have place₁ : ∀ x, sa₁.locs = [bindingLoc x] → a₁.place = Place.binding d.f.act x := place₁
  have count₀ : (RowEvent.accesses acc₀).length = 0 := by
    rw [records₁, List.length_append, List.length_singleton] at count₁
    omega
  have start : s₀ = d.m.store := d.at_start path₀ count₀
  have single : RowEvent.accesses acc₁ = [a₁] := by
    rw [records₁, List.length_eq_zero_iff.mp count₀, List.nil_append]
  rw [count₀, form] at index₁
  rw [count₁, form] at index₂
  simp only [nodeAccesses, nodeAccessesFrom, select_accesses, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq] at index₁ index₂
  subst index₁ index₂
  have thereY := place₁ y rfl
  have thereX := place₂ x rfl
  -- The value taken, of the arm's variant.
  have fitY := live_fit d.start_live liveY declY
  obtain ⟨o, getY, fitO⟩ := holdsFit_get fitY (by simp [exemptUnder])
  simp only [exemptUnder, List.filterMap_nil] at fitO
  have value : leafValue d.widths d.context d.input (rowStoreBefore d.R.code d.m d.st d.f) [a₁] 0
      (.use (wholeOf y) .move) = some (.owned o) := by
    have len : (leafAccesses d.widths d.context d.input (.use (wholeOf y) .move)).length = 1 := by
      simp [leafAccesses, resolveAccesses, holderOf, writtenSteps, wholeOf]
    simp only [leafValue, len, foundAt]
    simp [rowStoreBefore, thereY, getY]
  have variant : ∃ hp ps, o = .agg hp v ps := by
    have h := (d.cut path₁).variants
    have h : variantsHeldTo d.widths d.context (rowStoreBefore d.R.code d.m d.st d.f) (RowEvent.accesses acc₁) 0 0 d.input
      d.node.evs = true := h
    rw [form, single] at h
    have len : (leafAccesses d.widths d.context d.input (.use (wholeOf y) .move)).length = 1 := by
      simp [leafAccesses, resolveAccesses, holderOf, writtenSteps, wholeOf]
    simp only [variantsHeldTo, len, Bool.and_eq_true] at h
    have held := h.1
    simp only [variantHeld, value] at held
    cases o with
    | agg hp tag ps =>
      have eq : tag = v := by simpa using held
      exact ⟨hp, ps, by rw [eq]⟩
    | _ => simp at held
  -- The field bound.
  obtain ⟨w, put, stores⟩ := wrote₂ rfl
  rw [form, single] at stores
  simp only [nodeWriteAt, select_accesses, evWrites, value, List.length_cons, List.length_nil, writeEntryAt,
    Leaf.consumes] at stores
  rw [thereX] at put
  have getX := StateProof.get?_put_self put
  have typed : armFieldsTyped d.R.tc d.b (.use (wholeOf y) .move) (some v) [(x, i)] [] = true :=
    (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) mem).1
  have tyY : d.b.placeTy d.R.tc (wholeOf y) = some T := by
    have declY : d.b.decl? y = some (T, .own) := declY
    simp [Body.placeTy, wholeOf, declY, stepsTy]
  obtain ⟨t, declX, part⟩ := FitEdit.arm_fit typed tyY ⟨_, fitO⟩ (fun n eq => by cases eq; exact variant)
    (List.mem_singleton_self (x, i))
  refine d.ready_after transfers ordinary form [y, x] (fun R other => ?_) (fun n hn => ?_) ?_ (fun n hn t' decl => ?_)
  · rw [RowTail.advance_root move₂ R fun _ eq => ?_, RowTail.advance_root move₁ R fun _ eq => ?_, start]
    · exact other y (by simp) (by rw [← eq, thereY]; rfl)
    · exact other x (by simp) (by rw [← eq, thereX]; rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨own, .inr ⟨wholeOf n, List.mem_singleton_self _, root⟩⟩
    · exact ⟨by simp [Body.isOwn, declX], .inl (List.mem_singleton_self _)⟩
  · intro n ok
    rw [shape] at ok
    have taken := (FirstEvent.leaf d.context (d.input, []) (.use (wholeOf y) .move)).1
    exact (taken.trans (write_restricts d.context _ (wholeOf x))).valid n ok
  · obtain rfl : n = x := List.mem_singleton.mp hn
    obtain rfl : t' = t := (Prod.mk.inj (Option.some.inj (decl.symm.trans declX))).1
    cases found : o.at? [i] with
    | none => simp [Written.stores, Written.leaves, heldPart, found] at stores
    | some u =>
      obtain ⟨m, fit⟩ := part u found
      obtain rfl : w = .owned u := by simpa [Written.stores, Written.leaves, heldPart, found] using stores
      exact FitEdit.fit_of_get getX fit

/-- A row of a selection that takes a whole binding and binds one field, and
an event of one access, goes on at each of its cuts. -/
theorem selection_goes {y x : String} {v i : Nat} {e : Ev Ty}
    (transfers : transfersFollowTailCalls d.R.prog = true)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (form : d.node.evs = [.select (.use (wholeOf y) .move) v [(x, i)] [], e])
    (single : (evAccesses d.widths d.context (d.after [.select (.use (wholeOf y) .move) v [(x, i)] []]) 1 e).length = 1) :
    d.row.StartsDefined d.st.reach d.store := by
  have ordinary := d.ordinary form
  have first : nodeAccesses d.widths d.context d.input [.select (.use (wholeOf y) .move) v [(x, i)] []] =
      [⟨.consume, [bindingLoc y], false, some (wholeOf y), none⟩, ⟨.write, [bindingLoc x], false, none, none⟩] := by
    simp only [nodeAccesses, nodeAccessesFrom, select_accesses, List.append_nil]
  have split : nodeAccesses d.widths d.context d.input d.node.evs =
      nodeAccesses d.widths d.context d.input [.select (.use (wholeOf y) .move) v [(x, i)] []] ++
        evAccesses d.widths d.context (d.after [.select (.use (wholeOf y) .move) v [(x, i)] []]) 1 e := by
    rw [form, show [Ev.select (.use (wholeOf y) .move) v [(x, i)] [], e] =
      [.select (.use (wholeOf y) .move) v [(x, i)] []] ++ [e] from rfl]
    unfold nodeAccesses
    rw [nodeAccessesFrom_append]
    simp only [nodeAccessesFrom, List.append_nil]
    rfl
  rcases (by omega : d.made = 0 ∨ d.made = 1 ∨ d.made = 2 ∨ 3 ≤ d.made) with none_ | one | two | more
  · exact d.start_defined transfers named none_
  · cases starts : d.row.attempt d.st.reach with
    | finish => simp only [Row.StartsDefined, starts]
    | outside why => simpa only [Row.StartsDefined, starts] using d.outside starts
    | access a value =>
      obtain ⟨plain, sa, index, matched, _⟩ := d.next starts
      rw [split, first, one] at index
      simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at index
      subst index
      have kind : a.kind = .write := by
        have h := matched
        simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.1.1
      simp only [Row.StartsDefined, starts]
      exact binding_defined (d.active transfers) starts plain (at_binding matched rfl) fun nw => absurd kind nw
  · refine first_defined named (pre := [.select (.use (wholeOf y) .move) v [(x, i)] []]) (post := []) form
      ⟨⟨[e], form.symm⟩, by rw [first, two]; rfl⟩ ?_ ?_ (d.ready_after_select transfers ordinary form two)
    · unfold Node.transfers at ordinary
      simpa using List.any_eq_false.mp ordinary e (by rw [form]; simp)
    · intro none_
      rw [show evAccesses d.widths d.context (d.after [.select (.use (wholeOf y) .move) v [(x, i)] []]) 1 e = [] from none_]
        at single
      cases single
  · refine d.ended ?_
    rw [split, first, List.length_append, single]
    exact more

end RowPart

/-! ## The rows of a realized program -/

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {input : AState Ty}

/-- OWN-17 and SET-1: in a realized run whose rows attempt what their nodes
do, a row of an initialization with literals and an event of one access is
stuck for no reason of chapter 7's. -/
theorem literal_init_not_stuck {x : String} {src : Src Ty} {e : Ev Ty} (reached : R.Reached m)
    (attempt : RowsAttemptTheirNode R) (transfers : transfersFollowTailCalls R.prog = true)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (run : RunningFrame R.code R.env m s st f)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (state : R.stateAt fn j = some input) (form : node.evs = [.init x src, e])
    (quiet : src.leaves.flatMap (leafAccesses (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) input) = [])
    (single : (evAccesses (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) (evStep (ctxAt R.tc (R.pr fn) b j) input (.init x src)).1
      1 e).length = 1) :
    ∀ why, execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .stuck why →
      stuckOwner why ≠ some .ownership :=
  Row.not_stuck (fun _ _ _ path => (RowPart.ofPrefix reached attempt run point body atNode state path).literal_init_goes
    transfers named form quiet single) _ _ _ .entry

/-- OWN-1, OWN-17 and STATE-2: the same of a row of a selection that takes a
whole binding and binds one field, and an event of one access. -/
theorem selection_not_stuck {y x : String} {v i : Nat} {e : Ev Ty} (reached : R.Reached m)
    (attempt : RowsAttemptTheirNode R) (transfers : transfersFollowTailCalls R.prog = true)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (run : RunningFrame R.code R.env m s st f)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (state : R.stateAt fn j = some input)
    (form : node.evs = [.select (.use (wholeOf y) .move) v [(x, i)] [], e])
    (single : (evAccesses (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) (evStep (ctxAt R.tc (R.pr fn) b j) input
      (.select (.use (wholeOf y) .move) v [(x, i)] [])).1 1 e).length = 1) :
    ∀ why, execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .stuck why →
      stuckOwner why ≠ some .ownership :=
  Row.not_stuck (fun _ _ _ path => (RowPart.ofPrefix reached attempt run point body atNode state path).selection_goes
    transfers named form single) _ _ _ .entry

end

end Kernel
