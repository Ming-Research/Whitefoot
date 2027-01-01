module

public import Whitefoot.DescribeProof.Expressions.BorrowStores
public import Whitefoot.DescribeProof.Forms.Edges
public import Whitefoot.DescribeProof.Complete
public import Whitefoot.DescribeProof.History
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.FirstAccess
public import Whitefoot.StateProof.Beside
public import Whitefoot.ConcurrencyProof.ReplayEdits
public import Whitefoot.ConcurrencyProof.FrameStep

/-!
# A row that has taken places its acts still have (part L8, #2122)

A row that moves a part out of an owner leaves the part's place without a value
at once. The acts of its edge read the part, and end the owner after all the
values the statement holds are bound. In between, the row's store has a hole
where the acts' store has a value, and a reference into the part is ended in the
trace and still valid at the arrival. `Stood` asks for equal stores and equal
validity, so it holds only before the first such part and after the last owner
has ended.

`Holed` compares the two stores apart from the places taken, `Lagging` is what
the arrival has of the row's store and records there, and `Ahead` is `Stood` with
such places: the row stands at a store of its own. A walk of
operands gives the same value from both stores (`beside`) where it makes no
access that overlaps a place taken. That no later operand of an accepted program
does is `OperandsApart`, a premise here: #2033 proves it of the operands of one
event, and #2122 of those of different events of a row.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

/-! ## Stores that differ at places taken -/

/-- The store `s` holds what `t` does at every place that overlaps none of
`taken`, what it holds complete anywhere, `t` holds there, and a place that
exists in it exists in `t`. -/
structure Holed (taken : List Place) (s t : Store) : Prop where
  same : ∀ p, (∀ q ∈ taken, q.overlaps p = false) → s.get? p = t.get? p
  complete : KeepsComplete s t
  acts : s.acts = t.acts
  remain : PlacesRemain s t

theorem overlaps_root {q : Place} {r : Root} {path : Path} (apart : q.root ≠ r) : q.overlaps ⟨r, path⟩ = false := by
  simp [Place.overlaps, Place.covers, apart, Ne.symm apart]

/-- One of two places that overlap is the other or a part of it. -/
theorem overlap_cases {q p : Place} (over : q.overlaps p = true) :
    (∃ rest, p = ⟨q.root, q.path ++ rest⟩) ∨ ∃ i rest, q = ⟨p.root, p.path ++ i :: rest⟩ := by
  obtain ⟨r, path⟩ := q
  obtain ⟨r', tail⟩ := p
  simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isPrefixOf_iff_prefix] at over
  rcases over with ⟨rfl, rest, rfl⟩ | ⟨rfl, rest, rfl⟩
  · exact .inl ⟨rest, rfl⟩
  · cases rest with
    | nil => exact .inl ⟨[], by simp⟩
    | cons i rest => exact .inr ⟨i, rest, rfl⟩

/-- What a value is once a part of it is taken. -/
theorem get?_put_above {s s' : Store} {p : Place} {i : Nat} {rest : Path}
    (put : s.put ⟨p.root, p.path ++ i :: rest⟩ none = some s') :
    ∃ v v', s.get? p = some (.owned v) ∧ s'.get? p = some (.owned v') ∧ v.setAt (i :: rest) none = some v' := by
  obtain ⟨r, tail⟩ := p
  cases tail with
  | nil =>
    obtain ⟨y, v, v', none_, root, set, rfl⟩ := StateProof.put_part put
    cases y with
    | some _ => cases none_
    | none => exact ⟨v, v', by simp [Store.get?, root], by simp [Store.get?, Store.root?_setRoot_self], set⟩
  | cons k ks =>
    have put : s.put ⟨r, k :: (ks ++ i :: rest)⟩ none = some s' := put
    obtain ⟨y, v, v', none_, root, set, rfl⟩ := StateProof.put_part put
    cases y with
    | some _ => cases none_
    | none =>
      obtain ⟨x, x', one, two, below⟩ := StateProof.setAt_above (k :: ks) i rest v v' none set
      exact ⟨x, x', by simp [Store.get?, root, one], by simp [Store.get?, Store.root?_setRoot_self, two], below⟩

/-- A place that holds nothing holds nothing after another is taken. -/
theorem put_shrinks {s s' : Store} {q p : Place} (put : s.put q none = some s') (none_ : s.get? p = none) :
    s'.get? p = none := by
  cases over : q.overlaps p with
  | false => rw [StateProof.get?_put_apart put over]; exact none_
  | true =>
    rcases overlap_cases over with ⟨rest, rfl⟩ | ⟨i, rest, rfl⟩
    · exact get?_below (StateProof.get?_put_self put) rest
    · obtain ⟨v, _, here, _⟩ := get?_put_above put
      rw [here] at none_
      cases none_

theorem Holed.refl (t : Store) : Holed [] t t := ⟨fun _ _ => rfl, keepsComplete_refl t, rfl, .refl t⟩

namespace Holed

variable {taken : List Place} {s t s' t' : Store}

theorem root (h : Holed taken s t) {r : Root} (apart : ∀ q ∈ taken, q.root ≠ r) : s.root? r = t.root? r :=
  h.same ⟨r, []⟩ fun q mem => overlaps_root (apart q mem)

theorem alike (h : Holed [] s t) : Alike s t :=
  ⟨fun _ _ => (h.root fun _ mem => nomatch mem).symm, fun _ _ _ => by rw [h.acts]⟩

theorem references (h : Holed taken s t) {σ : StateSetting} (st : State σ) (act : ActId) :
    KeepsReferences st act s t := by
  exact fun _ _ held there is => h.complete.references _ held there is

theorem rootExists (h : Holed taken s t) (r : Root) : s.rootExists r = t.rootExists r := by
  cases r <;> simp only [Store.rootExists, h.acts]

/-- The row takes a place the acts leave. -/
theorem take (h : Holed taken s t) {q : Place} (put : s.put q none = some s')
    (owned : ∀ x, s.get? q = some x → x.targets = none) : Holed (q :: taken) s' t where
  same p apart := (StateProof.get?_put_apart put (apart q List.mem_cons_self)).trans
    (h.same p fun x mem => apart x (List.mem_cons_of_mem _ mem))
  complete := by
    have was := KeepsComplete.of_consume put owned
    refine ⟨fun p x got whole => h.complete.kept p x (was.kept p x got whole) whole,
      fun r x there is => was.references r x (h.complete.references r x there is) is, fun p x y got there leaf => ?_,
      fun p x y got there => by
        obtain ⟨z, before, tag⟩ := consumed_tag put got
        exact tag.symm.trans (h.complete.tags p z y before there)⟩
    cases before : s.get? p with
    | none =>
      rw [put_shrinks put before] at got
      cases got
    | some z =>
      obtain rfl := h.complete.leaves p z y before there leaf
      exact was.leaves p x z got before leaf
  acts := (FrameStep.put_acts put).trans h.acts
  remain := h.remain.take put

/-- The row and the acts take one place. -/
theorem takeBoth (h : Holed taken s t) {q : Place} (apart : ∀ x ∈ taken, x.overlaps q = false)
    (one : s.put q none = some s') (two : t.put q none = some t') : Holed taken s' t' where
  same p away := by
    cases over : q.overlaps p with
    | false => rw [StateProof.get?_put_apart one over, StateProof.get?_put_apart two over]; exact h.same p away
    | true =>
      rcases overlap_cases over with ⟨rest, rfl⟩ | ⟨i, rest, rfl⟩
      · rw [get?_below (StateProof.get?_put_self one) rest, get?_below (StateProof.get?_put_self two) rest]
      · obtain ⟨v, v', here, there, set⟩ := get?_put_above one
        obtain ⟨w, w', here', there', set'⟩ := get?_put_above two
        rw [h.same p away, here'] at here
        cases here
        rw [set] at set'
        cases set'
        rw [there, there']
  complete := h.complete.consume one two
  acts := (FrameStep.put_acts one).trans (h.acts.trans (FrameStep.put_acts two).symm)
  remain := h.remain.takeBoth one two

/-- Both set a root, which ends the holes under it. -/
theorem close (h : Holed taken s t) (r : Root) (x : Option Held) :
    Holed (taken.filter fun q => !decide (q.root = r)) (s.setRoot r x) (t.setRoot r x) where
  same p away := by
    by_cases at_ : p.root = r
    · exact ReplayEdits.get?_of_root (by rw [at_, Store.root?_setRoot_self, Store.root?_setRoot_self])
    · rw [Store.get?_setRoot_other _ _ at_, Store.get?_setRoot_other _ _ at_]
      refine h.same p fun q mem => ?_
      by_cases under : q.root = r
      · exact overlaps_root (r := p.root) (path := p.path) fun e => at_ (e.symm.trans under)
      · exact away q (List.mem_filter.2 ⟨mem, by simp [under]⟩)
  complete := by
    have same : ∀ p : Place, p.root = r → (s.setRoot r x).get? p = (t.setRoot r x).get? p := fun p at_ =>
      ReplayEdits.get?_of_root (by rw [at_, Store.root?_setRoot_self, Store.root?_setRoot_self])
    constructor
    · intro p y got whole
      by_cases at_ : p.root = r
      · rw [← same p at_]
        exact got
      · rw [Store.get?_setRoot_other _ _ at_] at got ⊢
        exact h.complete.kept p y got whole
    · intro q y there is
      by_cases at_ : q = r
      · rw [at_, Store.root?_setRoot_self] at there ⊢
        exact there
      · rw [Store.root?_setRoot_other _ _ at_] at there ⊢
        exact h.complete.references q y there is
    · intro p y z got there leaf
      by_cases at_ : p.root = r
      · rw [same p at_, there] at got
        exact (Option.some.inj got).symm
      · rw [Store.get?_setRoot_other _ _ at_] at got there
        exact h.complete.leaves p y z got there leaf
    · intro p y z got there
      by_cases at_ : p.root = r
      · rw [same p at_, there] at got
        cases got
        rfl
      · rw [Store.get?_setRoot_other _ _ at_] at got there
        exact h.complete.tags p y z got there
  acts := by rw [FrameStep.setRoot_acts, FrameStep.setRoot_acts]; exact h.acts
  remain := h.remain.close h.acts r x

end Holed

/-- A place that holds a value exists, where its root does. -/
theorem exists_of_value {t : Store} {p : Place} {h : Held} (root : t.rootExists p.root = true)
    (got : t.get? p = some h) : t.placeExists p = true := by
  cases h with
  | owned v => exact (rel_placeExists_of_root root got).1
  | _ =>
    obtain ⟨r, path⟩ := p
    cases path with
    | nil => simpa [Store.placeExists] using root
    | cons i rest =>
      exfalso
      unfold Store.get? at got
      dsimp only at got
      split at got
      · rename_i empty
        exact absurd empty (List.cons_ne_nil _ _)
      · obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.1 got
        cases no
      · cases got

/-- An access that writes nothing and is apart from what was taken is defined in
the acts' store where it is in the row's. -/
theorem Holed.defined {taken : List Place} {s t : Store} (h : Holed taken s t) {x : Access} {holding : List ObjId}
    (reads : x.kind ≠ .write) (apart : ∀ q ∈ taken, q.overlaps x.place = false) (hd : x.defined s holding = true) :
    x.defined t holding = true := by
  have no : (x.kind == .write) = false := by simpa using reads
  simp only [Access.defined, no, Bool.false_or, Bool.and_eq_true] at hd ⊢
  obtain ⟨⟨there, holds⟩, admits⟩ := hd
  obtain ⟨v, got⟩ := Option.isSome_iff_exists.1 holds
  have got' : t.get? x.place = some v := (h.same _ apart).symm.trans got
  have root : s.rootExists x.place.root = true := by
    simp only [Store.placeExists, Bool.and_eq_true] at there
    exact there.1.1
  exact ⟨⟨exists_of_value (by rw [← h.rootExists]; exact root) got', by simp [Store.holds, got']⟩, admits⟩

/-! ## A walk from both stores -/

section Walk

variable {P : Type} {r : StrandReach} {α : Type}

/-- No read or consumption the row `x` makes from the store `s` overlaps a place
of `taken`. -/
def Clear (r : StrandReach) (x : Row P) (s : Store) (taken : List Place) : Prop :=
  ∀ row s' acc c added next u, RowPrefix r x s row s' acc → RowAdvance r row s' c added next u → c.kind ≠ .write →
    ∀ q ∈ taken, q.overlaps c.place = false

theorem Clear.after {x y : Row P} {s s' : Store} {taken : List Place} {acc : List RowEvent} (h : Clear r x s taken)
    (to : RowPrefix r x s y s' acc) : Clear r y s' taken :=
  fun _ _ _ _ _ _ _ more move => h _ _ _ _ _ _ _ (prefix_after to more) move

/-- The records `events` are of reads and of consumptions, which took from `t`
what `t'` has no more, and nothing at the places `taken`. -/
structure Eats (taken : List Place) (t t' : Store) (events : List RowEvent) : Prop where
  shrinks : ∀ p, t.get? p = none → t'.get? p = none
  kept : ∀ q ∈ taken, t'.get? q = t.get? q
  records : ∀ e ∈ events, ∃ c v, e = .access c v ∧
    (c.kind = .read ∨ c.kind = .consume ∧ (t.get? c.place).isSome = true ∧ t'.get? c.place = none)

theorem Eats.nil (taken : List Place) (t : Store) : Eats taken t t [] :=
  ⟨fun _ h => h, fun _ _ => rfl, fun _ mem => nomatch mem⟩

theorem Eats.append {taken : List Place} {t t1 t2 : Store} {xs ys : List RowEvent} (one : Eats taken t t1 xs)
    (two : Eats taken t1 t2 ys) : Eats taken t t2 (xs ++ ys) := by
  refine ⟨fun p none_ => two.shrinks p (one.shrinks p none_), fun q mem => (two.kept q mem).trans (one.kept q mem),
    fun e mem => ?_⟩
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨c, v, eq, read | ⟨kind, had, gone⟩⟩ := one.records e mem
    · exact ⟨c, v, eq, .inl read⟩
    · exact ⟨c, v, eq, .inr ⟨kind, had, two.shrinks _ gone⟩⟩
  · obtain ⟨c, v, eq, read | ⟨kind, had, gone⟩⟩ := two.records e mem
    · exact ⟨c, v, eq, .inl read⟩
    · refine ⟨c, v, eq, .inr ⟨kind, ?_, gone⟩⟩
      cases before : t.get? c.place with
      | some _ => rfl
      | none =>
        rw [one.shrinks _ before] at had
        cases had

theorem read_reason : stuckOwner "a read of a place that does not exist, holds no value or does not admit it" ≠
    some .operations := by decide +kernel

theorem consume_reason :
    stuckOwner "a consumption of a place that does not exist, holds no value or does not admit it" ≠
      some .operations := by decide +kernel

/-- Two rows run alike up to a value from two stores, of which the first has
holes: `x` goes on from there as `k` does with the value, and `y` ends in the
control that names it. A stop of `x` for a reason of an operation's is one of
`y`. -/
def Paired (r : StrandReach) (taken : List Place) (k : α → Row P) (mark : α → Control P) (x y : Row P) : Prop :=
  ∀ s t acc pre, Holed taken s t → Clear r x s taken →
    (∃ why, execRow r x s acc = .stuck why ∧
      (stuckOwner why = some .operations → execRow r y t pre = .stuck why)) ∨
    ∃ s' t' events a, RowPrefix r x s (k a) s' events ∧ execRow r x s acc = execRow r (k a) s' (acc ++ events) ∧
      execRow r y t pre = .ok t' (pre ++ events) (mark a) ∧ Holed taken s' t' ∧ Eats taken t t' events

variable {taken : List Place} {k : α → Row P} {mark : α → Control P}

theorem Paired.here (a : α) : Paired r taken k mark (k a) (.finish (mark a)) := fun s t acc pre holed _ =>
  .inr ⟨s, t, [], a, .entry, by rw [List.append_nil], by simp [execRow], holed, .nil _ t⟩

/-- One access of both rows, then the rest of each. -/
theorem Paired.step {x y x' y' : Row P} {s t s1 t1 : Store} {acc pre : List RowEvent} {e : RowEvent}
    (move : RowPrefix r x s x' s1 [e]) (runs : execRow r x s acc = execRow r x' s1 (acc ++ [e]))
    (runs' : execRow r y t pre = execRow r y' t1 (pre ++ [e])) (holed : Holed taken s1 t1) (clear : Clear r x s taken)
    (eats : Eats taken t t1 [e]) (rest : Paired r taken k mark x' y') :
    (∃ why, execRow r x s acc = .stuck why ∧
      (stuckOwner why = some .operations → execRow r y t pre = .stuck why)) ∨
    ∃ s' t' events a, RowPrefix r x s (k a) s' events ∧ execRow r x s acc = execRow r (k a) s' (acc ++ events) ∧
      execRow r y t pre = .ok t' (pre ++ events) (mark a) ∧ Holed taken s' t' ∧ Eats taken t t' events := by
  rcases rest s1 t1 (acc ++ [e]) (pre ++ [e]) holed (clear.after move) with
    ⟨why, one, two⟩ | ⟨s2, t2, events, a, to, one, two, holed, more⟩
  · exact .inl ⟨why, runs.trans one, fun owner => runs'.trans (two owner)⟩
  · refine .inr ⟨s2, t2, [e] ++ events, a, prefix_after move to, ?_, ?_, holed, eats.append more⟩
    · rw [runs, one, List.append_assoc]
    · rw [runs', two, List.append_assoc]

theorem Paired.operands : OperandRelation (Paired r taken k mark) where
  outside := fun why _ _ _ _ _ _ => .inl ⟨why, rfl, fun _ => rfl⟩
  read := by
    intro p f g rest s t acc pre holed clear
    cases hd : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined s r.holding with
    | false => exact .inl ⟨_, by simp only [execRow, hd], fun owner => absurd owner read_reason⟩
    | true =>
      cases hg : s.get? (p.redirectBy r.redirect) with
      | none => exact .inl ⟨_, by simp only [execRow, hd, hg], fun owner => absurd owner read_reason⟩
      | some h =>
        have move : RowAdvance r (.read p f) s { kind := .read, place := p.redirectBy r.redirect }
            [.access { kind := .read, place := p.redirectBy r.redirect } none] (f h) s := .read rfl hd hg
        have apart := clear _ _ _ _ _ _ _ .entry move (by simp)
        have hd' := holed.defined (by simp) apart hd
        have hg' : t.get? (p.redirectBy r.redirect) = some h := (holed.same _ apart).symm.trans hg
        exact Paired.step (prefix_one move) (by simp only [execRow, hd, hg]) (by simp only [execRow, hd', hg']) holed
          clear ⟨fun _ none_ => none_, fun _ _ => rfl, fun e mem => ⟨_, _, List.mem_singleton.1 mem, .inl rfl⟩⟩ (rest h)
  consume := by
    intro p f g m rest s t acc pre holed clear
    cases hd : ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := m } : Access).defined s
        r.writeHolding with
    | false => exact .inl ⟨_, by simp only [execRow, hd], fun owner => absurd owner consume_reason⟩
    | true =>
      cases hg : s.get? (p.redirectBy r.redirect) with
      | none => exact .inl ⟨_, by simp only [execRow, hd, hg], fun owner => absurd owner consume_reason⟩
      | some h =>
        cases hp : s.put (p.redirectBy r.redirect) none with
        | none => exact .inl ⟨_, by simp only [execRow, hd, hg, hp], fun owner => absurd owner consume_reason⟩
        | some s1 =>
          have move : RowAdvance r (.consume p f m) s
              { kind := .consume, place := p.redirectBy r.redirect, updateTarget := m }
              [.access { kind := .consume, place := p.redirectBy r.redirect, updateTarget := m }
                (if m then some h else none)] (f h) s1 := .consume rfl hd hg hp
          have apart := clear _ _ _ _ _ _ _ .entry move (by simp)
          have hd' := holed.defined (by simp) apart hd
          have hg' : t.get? (p.redirectBy r.redirect) = some h := (holed.same _ apart).symm.trans hg
          obtain ⟨t1, hp'⟩ := FirstAccess.put_none (s := t) (q := p.redirectBy r.redirect) (by simp [Store.holds, hg'])
          exact Paired.step (prefix_one move) (by simp only [execRow, hd, hg, hp])
            (by simp only [execRow, hd', hg', hp']) (holed.takeBoth apart hp hp') clear
            ⟨fun _ none_ => put_shrinks hp' none_,
              fun q mem => StateProof.get?_put_apart hp' ((StateProof.overlaps_comm _ _).trans (apart q mem)),
              fun e mem => ⟨_, _, List.mem_singleton.1 mem,
              .inr ⟨rfl, by simp [hg'], StateProof.get?_put_self hp'⟩⟩⟩ (rest h)

/-- What a walk of operands comes to from the row's store, given its end from
the acts' store: the same value, with the same records, into stores that differ
where they did, or a stop, which is the same one where an operation owns its
reason. -/
theorem beside {W : (α → Row P) → Row P} (names : ∀ a b, mark a = mark b → a = b)
    (paired : Paired r taken k mark (W k) (W fun a => .finish (mark a))) {s t : Store} (holed : Holed taken s t)
    (clear : Clear r (W k) s taken) {fin : WalkEnd α} (walk : Walks r t W fin) (acc : List RowEvent) :
    (∃ why, execRow r (W k) s acc = .stuck why ∧ (stuckOwner why = some .operations → fin = .stops why)) ∨
    ∃ s' t' events a, fin = .gives t' events a ∧ RowPrefix r (W k) s (k a) s' events ∧
      execRow r (W k) s acc = execRow r (k a) s' (acc ++ events) ∧ Holed taken s' t' ∧ Eats taken t t' events := by
  rcases paired s t acc [] holed clear with ⟨why, one, two⟩ | ⟨s', t', events, a, to, one, two, holed, eats⟩
  · refine .inl ⟨why, one, fun owner => ?_⟩
    have two := two owner
    cases fin with
    | stops why' =>
      have walk : ∀ k acc, execRow r (W k) t acc = .stuck why' := walk
      rw [walk] at two
      cases two
      rfl
    | gives t1 events b =>
      have walk : ∀ k acc, execRow r (W k) t acc = execRow r (k b) t1 (acc ++ events) := walk
      rw [walk] at two
      simp [execRow] at two
  · refine .inr ⟨s', t', events, a, ?_, to, one, holed, eats⟩
    cases fin with
    | stops why' =>
      have walk : ∀ k acc, execRow r (W k) t acc = .stuck why' := walk
      rw [walk] at two
      cases two
    | gives t1 more b =>
      have walk : ∀ k acc, execRow r (W k) t acc = execRow r (k b) t1 (acc ++ more) := walk
      rw [walk] at two
      simp only [execRow, RowResult.ok.injEq, List.nil_append] at two
      obtain ⟨rfl, rfl, m⟩ := two
      rw [names _ _ m]

section Source

variable (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)

theorem beside_atom (n : Tree) {k : Held → Row P} {s t : Store} (holed : Holed taken s t)
    (clear : Clear r (withAtom prm src act scope fuel n k) s taken) {fin : WalkEnd Held}
    (walk : Walks (Q := P) r t (withAtom prm src act scope fuel n) fin) (acc : List RowEvent) :
    (∃ why, execRow r (withAtom prm src act scope fuel n k) s acc = .stuck why ∧
      (stuckOwner why = some .operations → fin = .stops why)) ∨
    ∃ s' t' events h, fin = .gives t' events h ∧
      RowPrefix r (withAtom prm src act scope fuel n k) s (k h) s' events ∧
      execRow r (withAtom prm src act scope fuel n k) s acc = execRow r (k h) s' (acc ++ events) ∧ Holed taken s' t' ∧
      Eats taken t t' events :=
  beside heldMark_names ((Paired.operands.operands prm src act scope fuel).1 n k (fun h => .finish (heldMark h))
    fun h => Paired.here h) holed clear walk acc

theorem beside_place (n : Tree) {k : KeyedPlace → Row P} {s t : Store} (holed : Holed taken s t)
    (clear : Clear r (withPlace prm src act scope fuel n k) s taken) {fin : WalkEnd KeyedPlace}
    (walk : Walks (Q := P) r t (withPlace prm src act scope fuel n) fin) (acc : List RowEvent) :
    (∃ why, execRow r (withPlace prm src act scope fuel n k) s acc = .stuck why ∧
      (stuckOwner why = some .operations → fin = .stops why)) ∨
    ∃ s' t' events p, fin = .gives t' events p ∧
      RowPrefix r (withPlace prm src act scope fuel n k) s (k p) s' events ∧
      execRow r (withPlace prm src act scope fuel n k) s acc = execRow r (k p) s' (acc ++ events) ∧ Holed taken s' t' ∧
      Eats taken t t' events :=
  beside placeMark_names ((Paired.operands.operands prm src act scope fuel).2.1 n k (fun p => .finish (placeMark p))
    fun p => Paired.here p) holed clear walk acc

end Source

end Walk

/-! ## Part of the way, with places taken -/

/-- No read or consumption of the row `start` overlaps a part of a binding that
an earlier consumption of it took. An owner a part moves out of is not live
after it [OWN-17], so no later operand of an accepted program names it
(`operands_apart_row`). -/
def OperandsApart {P : Type} (r : StrandReach) (start : Row P) (initial : Store) : Prop :=
  ∀ row s acc c added next t, RowPrefix r start initial row s acc → RowAdvance r row s c added next t →
    c.kind ≠ .write → ∀ x v, RowEvent.access x v ∈ acc → x.kind = .consume → x.place.path ≠ [] →
      x.place.overlaps c.place = false

/-- The trace after the records `acc` of a row of strand `s`. -/
abbrev tracedBy {P : Type} (m : Machine P) (s : StrandId) (acc : List RowEvent) : History :=
  (m.emit s (acc.map RowEvent.toEvKind)).trace

theorem rowTrace_push {P : Type} {m : Machine P} (recording : m.record = true) (s : StrandId) (acc : List RowEvent)
    (e : RowEvent) : tracedBy m s (acc ++ [e]) = (tracedBy m s acc).push ⟨s, e.toEvKind, m.originOf s, false⟩ := by
  unfold tracedBy Machine.emit
  rw [ite_eq_left recording, ite_eq_left recording]
  apply Array.ext'
  simp

/-- After a write at `p`, a reference that stands in another root is valid where
it was and the write ends it not. -/
theorem valid_after_written {t : History} {p : Place} {v : Held} {c : Access} (write : c.kind = .write)
    (place : c.place = p) (s o : StrandId) {r : Root} {held : Held} (apart : p.root ≠ r)
    (last : Kernel.refValid t r = true → ∃ i, lastBind t r = some (i, held.targets.getD [], held.support)) :
    Kernel.refValid (Creation.appendEvents t s o ((RowEvent.ofWrite c p v).map RowEvent.toEvKind)) r =
      (Kernel.refValid t r && !held.endedBy (.write p)) := by
  have kind : invEvOf (fun _ => none) (⟨s, .access c, o, false⟩ : Event)
      (some (r, held.targets.getD [], held.support)) = some (.write p) := by
    simp [invEvOf, write, place]
  have quiet : OtherSteps.Unbinding (⟨s, .access c, o, false⟩ : Event) := fun _ _ _ h => nomatch h
  unfold RowEvent.ofWrite
  split
  · simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, Creation.append_cons, Creation.append_nil]
    rw [valid_after_bind rfl apart]
    exact valid_after_change last kind quiet rfl
  · simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, Creation.append_cons, Creation.append_nil]
    exact valid_after_change last kind quiet rfl

/-- A reference stands in a whole root. -/
theorem root_of_reference {t : Store} {q : Place} {h : Held} (got : t.get? q = some h)
    (refers : h.targets.isNone = false) : t.root? q.root = some h := by
  obtain ⟨r, path⟩ := q
  cases path with
  | nil => exact got
  | cons i rest =>
    exfalso
    unfold Store.get? at got
    dsimp only at got
    split at got
    · rename_i empty
      exact absurd empty (List.cons_ne_nil _ _)
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 got
      cases refers
    · cases got

section Ahead

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
  {st0 : State (R.setting src)} {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}
  {strand : Strand SourcePt} {taken : List Place} {acc : List RowEvent} {s0 : Store}

variable (R src m s f st0) in
/-- The acts `done` left the arrival `a`, and the records `acc` the store `s0`,
which has nothing at the places `taken`, where the arrival still has an owned
value.

- `holed`: the stores differ at those places alone.
- `owned`: the arrival's store has an owned value there.
- `rooted`: a root of the state stands in the binding of each.
- `placed`: a root that holds a reference stands in the binding of its name.
- `valid`: a reference valid in the trace is valid at the arrival.
- `logged`: the trace's last record of each reference the store `s0` holds is
  of it.
- `exact`: a reference the arrival holds and counts as valid is valid in the
  trace, or the consumption of a place taken ended it. -/
structure Lagging (acc : List RowEvent) (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src))
    (taken : List Place) (s0 : Store) : Prop where
  holed : Holed taken s0 a.store
  owned : ∀ q ∈ taken, ∃ v, a.store.get? q = some (.owned v)
  rooted : ∀ q ∈ taken, ∃ r ∈ (st0.applyAll done).roots, ∃ p, a.place r.1 = some p ∧ p.root = q.root
  placed : ∀ r ∈ (st0.applyAll done).roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
    held.targets.isNone = false → q.root = .binding f.readAct r.1
  valid : ValidWith m s f.readAct acc (st0.applyAll done) a
  logged : ExitHistory.Logged s0 (tracedBy m s acc)
  exact : ∀ r ∈ (st0.applyAll done).roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
    held.targets.isNone = false → (R.setting src).refValid a.history q.root = true →
      Kernel.refValid (tracedBy m s acc) q.root = true ∨ ∃ x ∈ taken, held.endedBy (.consume x) = true

/-- A root that holds a reference has no place taken under it, so the row's
store has the reference too. -/
theorem Lagging.reference (h : Lagging R src m s f st0 acc done a taken s0) {q : Place} {held : Held}
    (got : a.store.get? q = some held) (refers : held.targets.isNone = false) : s0.root? q.root = some held := by
  have root := root_of_reference got refers
  rw [h.holed.root ?_]
  · exact root
  · intro x mem same
    obtain ⟨v, there⟩ := h.owned x mem
    obtain ⟨w, whole, _⟩ := rel_get?_owned (r := x.root) (path := x.path) there
    rw [same, root] at whole
    cases whole
    cases refers

/-- The trace's last record of a reference the arrival holds. -/
theorem Lagging.last (h : Lagging R src m s f st0 acc done a taken s0) {q : Place} {held : Held}
    (got : a.store.get? q = some held) (refers : held.targets.isNone = false) :
    ∃ i, lastBind (tracedBy m s acc) q.root = some (i, held.targets.getD [], held.support) := by
  cases targets : held.targets with
  | none => simp [targets] at refers
  | some ts =>
    obtain ⟨i, _, last, _⟩ := h.logged _ _ _ (h.reference got refers) targets
    exact ⟨i, last⟩

variable (R src m s f st0) in
/-- The strand's row came to stand before `row`, at the store `s0` and after the
records `acc`, while its acts lag behind it (`Lagging`): a consumption of the
row took each of the places `taken` (`eaten`). -/
structure Ahead (strand : Strand SourcePt) (row : Row SourcePt) (acc : List RowEvent)
    (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) (taken : List Place) (s0 : Store) : Prop
    extends Lagging R src m s f st0 acc done a taken s0 where
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row s0 acc
  eaten : ∀ q ∈ taken, q.path ≠ [] ∧ ∃ x v, RowEvent.access x v ∈ acc ∧ x.kind = .consume ∧ x.place = q

/-- A row that stands where its acts do has taken nothing. -/
theorem Stood.ahead {row : Row SourcePt} (stood : Stood R src m s f st0 strand row acc done a)
    (placed : ∀ r ∈ (st0.applyAll done).roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
      held.targets.isNone = false → q.root = .binding f.readAct r.1)
    (logged : ExitHistory.Logged a.store (tracedBy m s acc)) :
    Ahead R src m s f st0 strand row acc done a [] a.store where
  path := stood.path
  holed := .refl _
  eaten := fun _ mem => nomatch mem
  owned := fun _ mem => nomatch mem
  rooted := fun _ mem => nomatch mem
  placed := placed
  valid := stood.valid.validWith
  logged := logged
  exact := by
    intro r mem q at_ held got refers valid
    rw [placed r mem q at_ held got refers] at valid ⊢
    exact .inl ((stood.valid r mem).symm.trans valid)

namespace Ahead

/-- The rest of the row keeps clear of the places taken. -/
theorem clear {row : Row SourcePt} (h : Ahead R src m s f st0 strand row acc done a taken s0)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store) :
    Clear strand.reach row s0 taken := by
  intro row' s' more c added next u to move reads q mem
  obtain ⟨part, x, v, inside, kind, rfl⟩ := h.eaten q mem
  exact apart _ _ _ _ _ _ _ (prefix_after h.path to) move reads x v (List.mem_append_left _ inside) kind part

/-- The row consumes a place its acts read. -/
theorem take {p : Place} {k : Held → Row SourcePt} {s1 : Store} {v : Owned}
    (h : Ahead R src m s f st0 strand (.consume p k) acc done a taken s0) (recording : m.record = true)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store)
    (hd : ({ kind := .consume, place := p.redirectBy strand.reach.redirect } : Access).defined s0
      strand.reach.writeHolding = true)
    (hg : s0.get? (p.redirectBy strand.reach.redirect) = some (.owned v))
    (hp : s0.put (p.redirectBy strand.reach.redirect) none = some s1)
    (part : (p.redirectBy strand.reach.redirect).path ≠ [])
    (named : ∃ r ∈ (st0.applyAll done).roots, ∃ q, a.place r.1 = some q ∧
      q.root = (p.redirectBy strand.reach.redirect).root) :
    Ahead R src m s f st0 strand (k (.owned v))
      (acc ++ [.access { kind := .consume, place := p.redirectBy strand.reach.redirect } none]) done a
      (p.redirectBy strand.reach.redirect :: taken) s1 := by
  have move : RowAdvance strand.reach (.consume p k) s0
      { kind := .consume, place := p.redirectBy strand.reach.redirect }
      [.access { kind := .consume, place := p.redirectBy strand.reach.redirect } none] (k (.owned v)) s1 :=
    .consume rfl hd hg hp
  have away := h.clear apart _ _ _ _ _ _ _ .entry move (by simp)
  have quiet : ∀ o, OtherSteps.Unbinding
      (⟨s, .access { kind := .consume, place := p.redirectBy strand.reach.redirect }, o, false⟩ : Event) :=
    fun _ _ _ _ no => nomatch no
  refine ⟨⟨h.holed.take hp fun x got => by rw [hg] at got; cases got; rfl, ?owned, ?rooted, h.placed, ?valid, ?logged, ?exactly⟩, .step h.path move, ?eaten⟩
  case eaten =>
    intro q mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨part, _, _, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨proper, x, w, inside, kind, eq⟩ := h.eaten q mem
      exact ⟨proper, x, w, List.mem_append_left _ inside, kind, eq⟩
  case owned =>
    intro q mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨v, (h.holed.same _ away).symm.trans hg⟩
    · exact h.owned q mem
  case rooted =>
    intro q mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact named
    · exact h.rooted q mem
  case valid =>
    refine List.all_eq_true.2 fun r mem => ?_
    have old := List.all_eq_true.1 h.valid r mem
    show (!Kernel.refValid (tracedBy m s (acc ++ [_])) (.binding f.readAct r.1) ||
      (R.setting src).refValid a.history (.binding f.readAct r.1)) = true
    cases now : Kernel.refValid (tracedBy m s (acc ++
        [.access { kind := .consume, place := p.redirectBy strand.reach.redirect } none])) (.binding f.readAct r.1) with
    | false => rfl
    | true =>
      rw [rowTrace_push recording] at now
      have before := valid_before (OtherSteps.last_unbinding (quiet _)) now
      have old : (!Kernel.refValid (tracedBy m s acc) (.binding f.readAct r.1) ||
        (R.setting src).refValid a.history (.binding f.readAct r.1)) = true := old
      rw [before] at old
      exact old
  case logged =>
    rw [rowTrace_push recording]
    exact (h.logged.plain hp fun _ no => nomatch no).push _ (quiet _)
  case exactly =>
    intro r mem q at_ held got refers valid
    rcases h.exact r mem q at_ held got refers valid with old | ⟨x, inside, ended⟩
    · cases ends : held.endedBy (.consume (p.redirectBy strand.reach.redirect)) with
      | true => exact .inr ⟨_, List.mem_cons_self, ends⟩
      | false =>
        refine .inl ?_
        rw [rowTrace_push recording]
        show Kernel.refValid ((tracedBy m s acc).push
          ⟨s, .access { kind := .consume, place := p.redirectBy strand.reach.redirect }, m.originOf s, false⟩) q.root = true
        rw [valid_after_change (fun _ => h.last got refers) (ev := .consume (p.redirectBy strand.reach.redirect))
          (by simp [invEvOf]) (quiet _) rfl, old, ends]
        rfl
    · exact .inr ⟨x, List.mem_cons_of_mem _ inside, ended⟩

end Ahead

end Ahead

end FormsProof

end Kernel
