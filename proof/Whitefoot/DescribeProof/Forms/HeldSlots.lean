import Whitefoot.DescribeProof.Forms.Unreferred
import Whitefoot.DescribeProof.RootTypes.Restored
import Whitefoot.SourceRowsProof

/-!
# The second row of a moved part consumes what the first one held (part L8, #2123)

A statement that moves a part of a binding holds its operands in bindings that
only the machine names, and its second row takes each of them by a `move`
[WIN-3]. The strand's edge then lets those bindings leave scope. That asks that
no valid reference selects a place of one (`Unselected`), which the consumption
of the whole binding gives (`unselected_consumed`), and no later record of the
row puts a reference anywhere (`Quiet`, `Spends`). An operand that is a borrow
may use a held value as an offset; a row that asks for owned values stops there
(`Stops`), so it consumes each held value or does not end (`moved_operands`).
-/

namespace Kernel

namespace FormsProof

open OtherSteps

/-! ## The trace -/

section Trace

variable {t : History} {x : Root} {e : Event}

/-- An event that puts no reference anywhere selects no new place. -/
theorem Unselected.push (un : Unselected t x) (quiet : Unbinding e) : Unselected (t.push e) x := by
  intro b i ts base last valid q mem
  have same : lastBind (t.push e) b = lastBind t b := last_unbinding quiet
  exact un b i ts base (same.symm.trans last) (DescribeProof.valid_before same valid) q mem

theorem Unselected.append : ∀ (new : List Event) {t : History}, Unselected t x → (∀ e ∈ new, Unbinding e) →
    Unselected (t ++ new.toArray) x
  | [], t, un, _ => by simpa using un
  | e :: new, t, un, quiet => by
    rw [ConsumeKeeps.append_cons_toArray]
    exact Unselected.append new (un.push (quiet e List.mem_cons_self)) fun e' mem =>
      quiet e' (List.mem_cons_of_mem _ mem)

/-- Once a whole root is consumed, no valid reference selects a place of it. -/
theorem unselected_consumed {a : Access} (kind : e.kind = .access a) (taken : a.kind = .consume)
    (plain : a.updateTarget = false) (whole : a.place = ⟨x, []⟩) : Unselected (t.push e) x := by
  have quiet : Unbinding e := fun _ _ _ h => by
    rw [kind] at h
    cases h
  intro b i ts base last valid q mem root
  have last' : lastBind t b = some (i, ts, base) := (last_unbinding quiet).symm.trans last
  have is : invEvOf (fun _ => none) e = some (.consume a.place) := by
    unfold invEvOf
    rw [kind]
    dsimp only
    rw [taken, plain]
    rfl
  obtain ⟨_, spares, _⟩ := valid_of_push last' quiet valid
  obtain ⟨targets, support, _⟩ := spares _ is
  have covers : a.place.covers q = true := by
    rw [whole]
    unfold Place.covers
    simp [root]
  rcases mem with mem | mem
  · have off := List.any_eq_false.1 targets q mem
    exact off covers
  · have support : base.places.any (rangePathEnds (.consume a.place)) = false := support
    have off := List.any_eq_false.1 support q mem
    exact off covers

end Trace

/-! ## What a row records -/

/-- A record that puts no reference anywhere. -/
def Binds : RowEvent → Prop
  | .access _ _ => False
  | .refBind _ _ _ => True

section Records

variable {P : Type} {m : Machine P} {s : StrandId} {x : Root}

/-- The trace with a row's records, where a whole root is consumed among them and
no later one puts a reference anywhere. -/
theorem unselected_emit (recording : m.record = true) {pre more : List RowEvent} {a : Access} {v : Option Held}
    (taken : a.kind = .consume) (plain : a.updateTarget = false) (whole : a.place = ⟨x, []⟩)
    (quiet : ∀ ev ∈ more, ¬ Binds ev) :
    Unselected (m.emit s ((pre ++ .access a v :: more).map RowEvent.toEvKind)).trace x := by
  let event : EvKind → Event := fun k => { strand := s, kind := k, origin := m.originOf s }
  have eq : (m.emit s ((pre ++ .access a v :: more).map RowEvent.toEvKind)).trace =
      ((m.trace ++ ((pre.map RowEvent.toEvKind).map event).toArray).push (event (.access a))) ++
        ((more.map RowEvent.toEvKind).map event).toArray := by
    apply Array.ext'
    simp [Machine.emit, recording, event, RowEvent.toEvKind]
  rw [eq]
  refine Unselected.append _ (unselected_consumed (a := a) rfl taken plain whole) fun e mem => ?_
  obtain ⟨k, inside, rfl⟩ := List.mem_map.1 mem
  obtain ⟨ev, there, rfl⟩ := List.mem_map.1 inside
  intro r ts b h
  cases ev with
  | access _ _ => cases h
  | refBind _ _ _ => exact quiet _ there trivial

end Records

/-! ## The rows -/

section Rows

variable {P : Type} {r : StrandReach}

variable (r) in
/-- However the row runs from here, it puts no reference anywhere. -/
def Quiet (row : Row P) : Prop := ∀ s acc t events c, execRow r row s acc = .ok t events c →
  ∃ more, events = acc ++ more ∧ ∀ ev ∈ more, ¬ Binds ev

variable (r) in
/-- However the row runs from here, it consumes the place `p`, and puts no
reference anywhere after that. -/
def Spends (p : Place) (row : Row P) : Prop := ∀ s acc t events c, execRow r row s acc = .ok t events c →
  ∃ pre v more, events = pre ++ .access { kind := .consume, place := p } v :: more ∧ ∀ ev ∈ more, ¬ Binds ev

variable (r) in
/-- The row does not run to an end from here. -/
def Stops (row : Row P) : Prop := ∀ s acc t events c, execRow r row s acc ≠ .ok t events c

theorem Stops.spends {row : Row P} (stops : Stops r row) (p : Place) : Spends r p row :=
  fun s acc t events c ran => absurd ran (stops s acc t events c)

theorem stops_outside (why : String) : Stops r (.outside why : Row P) := by
  intro s acc t events c ran
  rw [execRow] at ran
  cases ran

/-- A read or a consumption that ran went on from the value there. -/
theorem read_ran {p : Place} {k : Held → Row P} {s t : Store} {acc events : List RowEvent} {c : Control P}
    (ran : execRow r (.read p k) s acc = .ok t events c) : ∃ h a, execRow r (k h) s (acc ++ [.access a none]) =
      .ok t events c := by
  rw [execRow] at ran
  dsimp only at ran
  split at ran
  · exact ⟨_, _, ran⟩
  · cases ran

theorem consume_ran {p : Place} {k : Held → Row P} {mark : Bool} {s t : Store} {acc events : List RowEvent}
    {c : Control P} (ran : execRow r (.consume p k mark) s acc = .ok t events c) :
    ∃ h s' v, execRow r (k h) s'
      (acc ++ [.access { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } v]) =
        .ok t events c := by
  rw [execRow] at ran
  dsimp only at ran
  split at ran
  · exact ⟨_, _, _, ran⟩
  · cases ran

theorem quiet_operands : OperandRelation (fun (row _ : Row P) => Quiet r row) where
  outside why := fun s acc t events c ran => absurd ran (stops_outside why s acc t events c)
  read := by
    intro p k _ next s acc t events c ran
    obtain ⟨h, a, ran⟩ := read_ran ran
    obtain ⟨more, eq, quiet⟩ := next h _ _ _ _ _ ran
    refine ⟨.access a none :: more, by rw [eq, List.append_assoc]; rfl, fun ev mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact id
    · exact quiet ev mem
  consume := by
    intro p k _ mark next s acc t events c ran
    obtain ⟨h, s', v, ran⟩ := consume_ran ran
    obtain ⟨more, eq, quiet⟩ := next h _ _ _ _ _ ran
    refine ⟨.access { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark } v :: more,
      by rw [eq, List.append_assoc]; rfl, fun ev mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact id
    · exact quiet ev mem

theorem spends_operands (p : Place) : OperandRelation (fun (row _ : Row P) => Spends r p row) where
  outside why := (stops_outside why).spends p
  read := by
    intro q k _ next s acc t events c ran
    obtain ⟨h, a, ran⟩ := read_ran ran
    exact next h _ _ _ _ _ ran
  consume := by
    intro q k _ mark next s acc t events c ran
    obtain ⟨h, s', v, ran⟩ := consume_ran ran
    exact next h _ _ _ _ _ ran

theorem stops_operands : OperandRelation (fun (row _ : Row P) => Stops r row) where
  outside why := stops_outside why
  read := by
    intro q k _ next s acc t events c ran
    obtain ⟨h, a, ran⟩ := read_ran ran
    exact next h _ _ _ _ _ ran
  consume := by
    intro q k _ mark next s acc t events c ran
    obtain ⟨h, s', v, ran⟩ := consume_ran ran
    exact next h _ _ _ _ _ ran

theorem quiet_finish (c : Control P) : Quiet r (.finish c) := by
  intro s acc t events c' ran
  rw [execRow] at ran
  cases ran
  exact ⟨[], (List.append_nil _).symm, fun _ mem => absurd mem List.not_mem_nil⟩

theorem quiet_outside (why : String) : Quiet r (.outside why : Row P) :=
  fun s acc t events c ran => absurd ran (stops_outside why s acc t events c)

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

/-- A `move` of a whole binding consumes it. -/
theorem spends_move (straight : r.redirect = []) {x y : String} (there : scope.lookup x = some y)
    {k : Held → Row P} (rest : ∀ h, Quiet r (k h)) :
    Spends r (.binding act y) (withAtom prm src act scope fuel (moveOf x) k) := by
  have taken : Spends r (.binding act y) (.consume (.binding act y) k) := by
    intro s acc t events c ran
    obtain ⟨h, s', v, ran⟩ := consume_ran ran
    obtain ⟨more, eq, quiet⟩ := rest h _ _ _ _ _ ran
    refine ⟨acc, v, more, ?_, quiet⟩
    rw [eq, List.append_assoc, straight]
    rfl
  match fuel with
  | 0 =>
    rw [withAtom]
    exact (stops_outside _).spends _
  | 1 =>
    show Spends r _ (withPlace prm src act scope 0 (.node "place" [.node "pbase" [wordLeaf x]]) fun q => .consume q k)
    rw [withPlace]
    exact (stops_outside _).spends _
  | 2 =>
    show Spends r _ (match scope.lookup x with
      | some r' => withSteps prm src act scope 0 (Place.binding act r') [] _ | none => _)
    rw [there]
    dsimp only
    rw [withSteps]
    exact (stops_outside _).spends _
  | n + 3 =>
    show Spends r _ (match scope.lookup x with
      | some r' => withSteps prm src act scope (n + 1) (Place.binding act r') [] _ | none => _)
    rw [there]
    dsimp only
    rw [withSteps]
    exact taken

/-- A list of atoms with a `move` of a whole binding consumes it. -/
theorem spends_atoms (straight : r.redirect = []) {x y : String} (there : scope.lookup x = some y) :
    ∀ {ns : List Tree}, moveOf x ∈ ns → ∀ {k : List Held → Row P}, (∀ hs, Quiet r (k hs)) →
      Spends r (.binding act y) (withAtoms prm src act scope fuel ns k)
  | n :: ns, mem, k, rest => by
    rw [withAtoms]
    by_cases mine : n = moveOf x
    · rw [mine]
      exact spends_move straight there fun h => (quiet_operands (r := r)).atoms prm src act scope fuel ns _
        (fun vs => k (h :: vs)) fun hs => rest _
    · have mem : moveOf x ∈ ns := by
        rcases List.mem_cons.1 mem with eq | mem
        · exact absurd eq.symm mine
        · exact mem
      exact ((spends_operands _).operands prm src act scope fuel).1 n _ (fun h => withAtoms prm src act scope fuel ns
        fun vs => k (h :: vs)) fun h => spends_atoms straight there mem fun hs => rest _

/-- An atom that is a borrow. -/
def Borrowing (a : Tree) : Prop := ∃ amp p, a.kids = [.node "borrow_expr" [amp, p]]

/-- What a borrow gives is no owned value. -/
theorem stops_borrow {a : Tree} (borrow : Borrowing a) {k : Held → Row P}
    (rest : ∀ h, (∀ v, h ≠ .owned v) → Stops r (k h)) : Stops r (withAtom prm src act scope fuel a k) := by
  obtain ⟨amp, p, kids⟩ := borrow
  cases fuel with
  | zero =>
    rw [withAtom]
    exact stops_outside _
  | succ fuel =>
    have run : ∀ sub? base lo hi, Stops r (withRun sub? base lo hi k) := by
      intro sub? base lo hi
      unfold withRun
      repeat' first
        | exact stops_outside _
        | exact rest _ fun _ h => nomatch h
        | (apply (stops_operands (r := r)).read (l := fun _ => .outside ""); intro)
        | split
    have ofRun : ∀ (n : Nat) (rb : RunBorrow), Stops r (withRunOf prm src act scope n rb k) := by
      intro n rb
      cases n with
      | zero =>
        rw [withRunOf]
        exact stops_outside _
      | succ n =>
        rw [withRunOf]
        exact (stops_operands.operands prm src act scope n).2.1 _ _ (fun _ => .outside "") fun q =>
          stops_operands.runBase _ _ _ (fun _ => .outside "") fun base =>
            (stops_operands.operands prm src act scope n).1 _ _ (fun _ => .outside "") fun lo =>
              (stops_operands.operands prm src act scope n).1 _ _ (fun _ => .outside "") fun hi => run _ _ _ _
    rw [withAtom, kids]
    split
    · exact ofRun _ _
    · split
      · split
        · refine (stops_operands.operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun q =>
            stops_operands.read (l := fun _ => .outside "") q fun h => ?_
          unfold withEntriesLength
          split
          · exact rest _ fun _ h => nomatch h
          · exact stops_outside _
        · exact stops_outside _
      · exact (stops_operands.operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun q =>
          rest _ fun _ h => nomatch h

/-- A row that ends only where its operands are owned values stops where one is a
borrow. -/
theorem stops_atoms : ∀ {ns : List Tree}, (∃ b ∈ ns, Borrowing b) → ∀ {k : List Held → Row P},
    (∀ hs, hs.length = ns.length → (∃ h ∈ hs, ∀ v, h ≠ .owned v) → Stops r (k hs)) →
    Stops r (withAtoms prm src act scope fuel ns k)
  | [], ⟨_, mem, _⟩, _, _ => absurd mem List.not_mem_nil
  | n :: ns, borrow, k, rest => by
    rw [withAtoms]
    have more : (∃ b ∈ ns, Borrowing b) → ∀ h, Stops r (withAtoms prm src act scope fuel ns fun vs => k (h :: vs)) :=
      fun borrow h => stops_atoms borrow fun hs len ⟨h', mem, off⟩ =>
        rest _ (congrArg (· + 1) len) ⟨h', List.mem_cons_of_mem _ mem, off⟩
    obtain ⟨b, mem, is⟩ := borrow
    rcases List.mem_cons.1 mem with rfl | mem
    · refine stops_borrow is fun h off => ?_
      have all : ∀ (ns : List Tree) (k : List Held → Row P), (∀ hs, hs.length = ns.length → Stops r (k hs)) →
          Stops r (withAtoms prm src act scope fuel ns k) := by
        intro ns
        induction ns with
        | nil => exact fun k next => next [] rfl
        | cons n ns ih =>
          intro k next
          rw [withAtoms]
          exact (stops_operands.operands prm src act scope fuel).1 _ _ (fun _ => .outside "") fun h =>
            ih _ fun hs len => next _ (congrArg (· + 1) len)
      exact all ns _ fun hs len => rest _ (congrArg (· + 1) len) ⟨h, List.mem_cons_self, off⟩
    · exact (stops_operands.operands prm src act scope fuel).1 _ _ (fun _ => .outside "") (more ⟨b, mem, is⟩)

/-- Values one of which is a reference are not all owned. -/
theorem ownedAll_none : ∀ {hs : List Held}, (∃ h ∈ hs, ∀ v, h ≠ .owned v) → ownedAll hs = none
  | [], ⟨_, mem, _⟩ => absurd mem List.not_mem_nil
  | h :: hs, ⟨h', mem, off⟩ => by
    cases h with
    | owned v =>
      rcases List.mem_cons.1 mem with rfl | mem
      · exact absurd rfl (off v)
      · rw [ownedAll, ownedAll_none ⟨h', mem, off⟩]
        rfl
    | ref _ _ => rfl
    | range _ _ _ => rfl

end Rows

/-! ## The operands of the second row -/

section Operands

open DescribeProof.RootTypes

variable {scope : List (String × String)} {ended : List String}

/-- An operand as the second row reads it: a borrow still, or the held values are
those before and one that it moves. -/
theorem holdOperand_held (held : List (String × Tree)) {a : Tree} (atom : a.prod = "atom") :
    (holdOperand scope ended held a).1.prod = "atom" ∧
      ((Borrowing (holdOperand scope ended held a).1 ∧ Borrowing a) ∨
        ∀ z ∈ (holdOperand scope ended held a).2, z ∈ held ∨ (holdOperand scope ended held a).1 = moveOf z.1) := by
  unfold holdOperand
  split
  · rename_i amp base steps kids
    exact ⟨rfl, .inl ⟨⟨amp, _, rfl⟩, ⟨amp, _, kids⟩⟩⟩
  · unfold holdAtom
    split
    · exact ⟨atom, .inr fun z mem => .inl mem⟩
    · refine ⟨rfl, .inr fun z mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact .inl mem
      · rw [List.mem_singleton.1 mem]
        exact .inr rfl

/-- The second row of a statement with one expression: the statement with other
operands, as many, which move each held value or have a borrow among them. -/
theorem moved_operands {s e : Tree} {m : PartMove} (moves : partMove? scope s = some m) (one : rowExprs s = [e])
    (atoms : ∀ a ∈ operandsOf e, a.prod = "atom") :
    ∃ ops, m.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids ∧
      ops.length = (operandsOf e).length ∧ (∀ o ∈ ops, o.prod = "atom") ∧
      ∀ z ∈ m.held, moveOf z.1 ∈ ops ∨ (∃ b ∈ ops, Borrowing b) ∧ ∃ a ∈ operandsOf e, Borrowing a := by
  unfold partMove? at moves
  generalize endedOwners scope s = ended at moves
  cases ended with
  | nil => cases moves
  | cons owner owners =>
    have moves := Option.some.inj moves
    rw [one] at moves
    let I : List Tree → List Tree × List (String × Tree) → Prop := fun pre st =>
      st.1.length = pre.length ∧ (∀ o ∈ st.1, o.prod = "atom") ∧
        ∀ z ∈ st.2, moveOf z.1 ∈ st.1 ∨ (∃ b ∈ st.1, Borrowing b) ∧ ∃ a ∈ pre, Borrowing a
    have inner := folded_along (I := I) ((operandsOf e).drop (updateOperands s))
      ((operandsOf e).take (updateOperands s)) ((operandsOf e).take (updateOperands s), [])
      ⟨rfl, fun o mem => atoms o (List.mem_of_mem_take mem), fun _ mem => absurd mem List.not_mem_nil⟩
      (f := fun (done, held) a =>
        let (a', held) := holdOperand scope (owner :: owners) held a
        (done ++ [a'], held))
      fun pre st a ha h => by
        obtain ⟨done, held⟩ := st
        obtain ⟨len, prods, each⟩ := h
        obtain ⟨prod, new⟩ := holdOperand_held (scope := scope) (ended := owner :: owners) held
          (atoms a (List.mem_of_mem_drop ha))
        refine ⟨?_, fun o mem => ?_, fun z mem => ?_⟩
        · show (done ++ [_]).length = (pre ++ [a]).length
          rw [List.length_append, List.length_append]
          exact congrArg (· + 1) len
        · rcases List.mem_append.1 mem with mem | mem
          · exact prods o mem
          · rw [List.mem_singleton.1 mem]
            exact prod
        · rcases new with ⟨borrow, source⟩ | new
          · exact .inr ⟨⟨_, List.mem_append_right _ List.mem_cons_self, borrow⟩,
              ⟨a, List.mem_append_right _ List.mem_cons_self, source⟩⟩
          · rcases new z mem with old | here
            · rcases each z old with there | ⟨⟨b, hb, is⟩, ⟨a', ha', is'⟩⟩
              · exact .inl (List.mem_append_left _ there)
              · exact .inr ⟨⟨b, List.mem_append_left _ hb, is⟩, ⟨a', List.mem_append_left _ ha', is'⟩⟩
            · exact .inl (List.mem_append_right _ (List.mem_singleton.2 here.symm))
    rw [List.take_append_drop] at inner
    subst moves
    exact ⟨_, rfl, inner⟩

end Operands

end FormsProof

end Kernel
