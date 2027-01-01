module

public import Whitefoot.SafetyProof.HostSourceRow
public import Whitefoot.SafetyProof.HostOperands
public import Whitefoot.DescribeProof.Forms.Holes
public import Whitefoot.DescribeProof.Expressions.RowReads

/-! # A host operand read again after its row [GRAM-13, OWN-16]

The reader evaluates an operand of a host call in the store its row left.
An operand that made reads alone gives the same value there, where no later
operand took what it read. -/

@[expose] public section

namespace Kernel.MemberEntry

open DescribeProof

/-! ## Stores between two operands -/

/-- What the events did to a store. Only what an access other than a read
overlaps can differ. -/
def Left (before after : Store) (events : List RowEvent) : Prop :=
  after.acts = before.acts ∧ ∀ p, (∀ a v, .access a v ∈ events → a.kind ≠ .read → a.place.overlaps p = false) →
    after.get? p = before.get? p

theorem Left.refl (s : Store) : Left s s [] := ⟨rfl, fun _ _ => rfl⟩

theorem Left.append {s t u : Store} {one two : List RowEvent} (first : Left s t one) (second : Left t u two) :
    Left s u (one ++ two) :=
  ⟨second.1.trans first.1, fun p apart =>
    (second.2 p fun a v mem => apart a v (List.mem_append_right _ mem)).trans
      (first.2 p fun a v mem => apart a v (List.mem_append_left _ mem))⟩

/-- A row that read alone left its store as it was. -/
theorem Left.reads {s t : Store} {events : List RowEvent} (left : Left s t events) (reads : ∀ e ∈ events, e.IsRead)
    (p : Place) : t.get? p = s.get? p :=
  left.2 p fun _ _ mem other => absurd (reads _ mem) other

/-- The events are reads, each of a place the later store holds the same
value at. -/
def ReadAgain (before after : Store) (events : List RowEvent) : Prop :=
  after.acts = before.acts ∧
    ∀ e ∈ events, e.IsRead ∧ ∀ a v, e = .access a v → after.get? a.place = before.get? a.place

theorem statesIn_mem {s : Store} {o : ObjId} {path : Path} {h : Held} (got : s.get? ⟨.state o, path⟩ = some h) :
    o ∈ statesIn s := by
  have there : ∃ v, s.root? (.state o) = some v := by
    cases root : s.root? (.state o) with
    | some v => exact ⟨v, rfl⟩
    | none =>
      unfold Store.get? at got
      cases path <;> simp [root] at got
  obtain ⟨v, there⟩ := there
  unfold Store.root? at there
  obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.1 there
  refine List.mem_filterMap.2 ⟨e, List.mem_of_find?_eq_some found, ?_⟩
  obtain ⟨r, w⟩ := e
  have same : r = .state o := by simpa using List.find?_some found
  subst same
  rfl

/-- The reader admits a read the row made, where the value is still there. -/
theorem read_defined {s final : Store} {p : Place} {h : Held} {held : List ObjId}
    (ok : ({ kind := .read, place := p } : Access).defined s held = true) (acts : final.acts = s.acts)
    (got : final.get? p = some h) :
    ({ kind := .read, place := p } : Access).defined final (statesIn final) = true := by
  unfold Access.defined at ok ⊢
  simp only [Bool.and_eq_true] at ok ⊢
  have root : final.rootExists p.root = true := by
    have before := ok.1.1
    unfold Store.placeExists at before
    simp only [Bool.and_eq_true] at before
    have before := before.1.1
    unfold Store.rootExists at before ⊢
    cases at_ : p.root with
    | binding a x =>
      rw [at_] at before
      dsimp only at before ⊢
      rw [acts]
      exact before
    | _ => rfl
  refine ⟨⟨FormsProof.exists_of_value root got, ?_⟩, ?_⟩
  · rw [Bool.or_eq_true]
    exact .inr (by unfold Store.holds; rw [got]; rfl)
  · obtain ⟨r, path⟩ := p
    cases r with
    | state o => exact List.contains_iff_mem.mpr (statesIn_mem got)
    | _ => rfl

/-! ## One operand -/

/-- The row with each place renamed, as a member's is. -/
structure Renames (T : Row SourcePt → Row SourcePt) (place : Place → Place) : Prop where
  outside : ∀ why, T (.outside why) = .outside why
  read : ∀ p k, T (.read p k) = .read (place p) fun h => T (k h)
  consume : ∀ p k mark, T (.consume p k mark) = .consume (place p) (fun h => T (k h)) mark

theorem asRun_renames (pt : SourcePt) (act : ActId) : ∃ place, Renames (asRun pt act) place := by
  unfold asRun
  split
  · rename_i w _
    exact ⟨w.place act, ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · exact ⟨id, ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩

/-- A row that runs to its end passes a value to its continuation. Where its
accesses up to there can be read again, the probe comes to the same value in
the later store. -/
def Replays (r : StrandReach) (T : Row SourcePt → Row SourcePt) (k mark : Held → Row SourcePt)
    (row probe : Row SourcePt) : Prop :=
  ∀ s acc after evs c, execRow r (T row) s acc = .ok after evs c →
    ∃ h mid own, execRow r (T (k h)) mid (acc ++ own) = .ok after evs c ∧ Left s mid own ∧
      ∀ final, ReadAgain s final own → ∀ acc', ∃ ev,
        execRow { holding := statesIn final } (T probe) final acc' =
          execRow { holding := statesIn final } (T (mark h)) final ev

section Operand

variable {r : StrandReach} {T : Row SourcePt → Row SourcePt} {place : Place → Place}
  {k mark : Held → Row SourcePt}

theorem replays_operands (straight : r.redirect = []) (names : Renames T place) :
    OperandRelation (Replays r T k mark) where
  outside := by
    intro why s acc after evs c ran
    rw [names.outside] at ran
    cases ran
  read := by
    intro p x y ih s acc after evs c ran
    rw [names.read, execRow, straight] at ran
    dsimp only [Place.redirectBy, List.find?] at ran
    split at ran
    · rename_i v ok there
      obtain ⟨h, mid, own, rest, left, again⟩ := ih v _ _ _ _ _ ran
      refine ⟨h, mid, .access { kind := .read, place := place p } none :: own, ?_, ?_, ?_⟩
      · rw [List.append_assoc] at rest
        exact rest
      · exact ⟨left.1, fun q apart => left.2 q fun a v mem => apart a v (List.mem_cons_of_mem _ mem)⟩
      · intro final kept acc'
        have got : final.get? (place p) = some v :=
          ((kept.2 _ List.mem_cons_self).2 _ _ rfl).trans there
        have ok' := read_defined ok kept.1 got
        obtain ⟨ev, eq⟩ := again final ⟨kept.1, fun e mem => kept.2 e (List.mem_cons_of_mem _ mem)⟩
          (acc' ++ [.access { kind := .read, place := place p } none])
        refine ⟨ev, ?_⟩
        rw [names.read, execRow]
        dsimp only [Place.redirectBy, List.find?]
        simp only [ok', got]
        exact eq
    · cases ran
  consume := by
    intro p x y m ih s acc after evs c ran
    rw [names.consume, execRow, straight] at ran
    dsimp only [Place.redirectBy, List.find?] at ran
    split at ran
    · rename_i v t ok there put
      obtain ⟨h, mid, own, rest, left, _⟩ := ih v _ _ _ _ _ ran
      refine ⟨h, mid, .access { kind := .consume, place := place p, updateTarget := m } (if m then some v else none) :: own,
        ?_, ?_, ?_⟩
      · rw [List.append_assoc] at rest
        exact rest
      · refine ⟨left.1.trans (FrameStep.put_acts put), fun q apart => ?_⟩
        refine (left.2 q fun a v mem => apart a v (List.mem_cons_of_mem _ mem)).trans ?_
        exact StateProof.get?_put_apart put (apart _ _ List.mem_cons_self fun h => nomatch (show AccessKind.consume = .read from h))
      · intro final kept
        have bad : AccessKind.consume = .read := (kept.2 _ List.mem_cons_self).1
        cases bad
    · cases ran

theorem replays_here (h : Held) : Replays r T k mark (k h) (mark h) := fun s acc _ _ _ ran =>
  ⟨h, s, [], by rw [List.append_nil]; exact ran, .refl s, fun _ _ acc' => ⟨acc', rfl⟩⟩

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

/-- Each operand of a list has its own segment of the row's events. Where
that can be read again, a probe of the operand alone gives the value the row
found. -/
theorem atoms_replay (straight : r.redirect = []) (names : Renames T place) :
    ∀ (as : List Tree) (marks : Nat → Held → Row SourcePt) (K : List Held → Row SourcePt) (s : Store)
      (acc : List RowEvent) (after : Store) (evs : List RowEvent) (c : Control SourcePt),
      execRow r (T (withAtoms prm src act scope fuel as K)) s acc = .ok after evs c →
      ∃ hs mid own, hs.length = as.length ∧ execRow r (T (K hs)) mid (acc ++ own) = .ok after evs c ∧
        Left s mid own ∧ ∀ (i : Nat) a h, as[i]? = some a → hs[i]? = some h →
          ∃ before pre mine post, own = pre ++ mine ++ post ∧ Left before mid (mine ++ post) ∧
            ∀ final, ReadAgain before final mine → ∀ acc', ∃ ev,
              execRow { holding := statesIn final } (T (withAtom prm src act scope fuel a (marks i))) final acc' =
                execRow { holding := statesIn final } (T (marks i h)) final ev
  | [], _, _, s, _, _, _, _, ran =>
    ⟨[], s, [], rfl, by rw [List.append_nil]; exact ran, .refl s, fun _ _ _ none_ => by simp at none_⟩
  | a :: as, marks, K, s, acc, after, evs, c, ran => by
    rw [withAtoms] at ran
    obtain ⟨h, t, mine, next, left, again⟩ :=
      ((replays_operands (k := fun v => withAtoms prm src act scope fuel as fun vs => K (v :: vs)) (mark := marks 0)
        straight names).operands prm src act scope fuel).1 a _ _ (fun h => replays_here h) _ _ _ _ _ ran
    obtain ⟨hs, mid, own, len, rest, left', each⟩ :=
      atoms_replay straight names as (fun i => marks (i + 1)) (fun vs => K (h :: vs)) _ _ _ _ _ next
    refine ⟨h :: hs, mid, mine ++ own, by rw [List.length_cons, List.length_cons, len], ?_, left.append left', ?_⟩
    · rw [← List.append_assoc]
      exact rest
    · intro i a' h' arg value
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at arg value
        cases arg
        cases value
        exact ⟨s, [], mine, own, rfl, left.append left', again⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at arg value
        obtain ⟨before, pre, part, post, eq, later, found⟩ := each i a' h' arg value
        exact ⟨before, mine ++ pre, part, post, by rw [eq]; simp only [List.append_assoc], later, found⟩

end Operand

/-! ## The operands of a host call -/

/-- The value as the strand at the point passes it. -/
def heldAs (pt : SourcePt) (act : ActId) (h : Held) : Held :=
  match pt.caller with
  | some (.member w) => w.held act h
  | _ => h

/-- Every argument a call passes is of its parameter's mode. -/
theorem passed_fits {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)}
    (pass : passArgs ps hs = .ok args) {i : Nat} {p : String × PassMode} {h : Held} (param : ps[i]? = some p)
    (value : hs[i]? = some h) : passArgs [p] [h] = .ok [(p.1, h)] := by
  induction ps generalizing hs args i with
  | nil => simp at param
  | cons q ps ih =>
    obtain ⟨x, m⟩ := q
    cases hs with
    | nil => cases pass
    | cons g hs =>
      rw [passArgs] at pass
      cases tail : passArgs ps hs with
      | error => rw [tail] at pass; cases pass
      | ok rest =>
        rw [tail] at pass
        cases i with
        | zero =>
          rw [List.getElem?_cons_zero] at param value
          cases param
          cases value
          cases m <;> cases h <;> first | rfl | cases pass
        | succ i =>
          rw [List.getElem?_cons_succ] at param value
          exact ih tail param value

section Call

variable {r : StrandReach} {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId}
  {scope : List (String × String)} {fuel : Nat}

/-- A call that passes the one value. -/
def probe (pt : SourcePt) (p : String × PassMode) (h : Held) : Row SourcePt :=
  withPassed [p] [h] fun args => .finish (.call pt args [] pt)

private theorem probed {p : String × PassMode} {h : Held} {s : Store} {reach : StrandReach} {ev : List RowEvent}
    (fits : passArgs [p] [h] = .ok [(p.1, h)]) :
    ∃ e rest dests q, execRow reach (asRun pt act (probe pt p h)) s ev =
      .ok s ev (.call e ((p.1, heldAs pt act h) :: rest) dests q) := by
  unfold probe withPassed asRun heldAs
  rw [fits]
  split
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

/-- The reader finds the value of an operand that can be read again. -/
theorem readHostAtom_of {p : String × PassMode} {atom : Tree} {h : Held} {final : Store}
    (fits : passArgs [p] [h] = .ok [(p.1, h)])
    (again : ∀ acc', ∃ ev, execRow { holding := statesIn final }
        (asRun pt act (withAtom prm src act scope fuel atom (probe pt p))) final acc' =
      execRow { holding := statesIn final } (asRun pt act (probe pt p h)) final ev) :
    readHostAtom prm src pt act scope fuel final p atom = some (heldAs pt act h) := by
  obtain ⟨ev, eq⟩ := again []
  obtain ⟨_, _, _, _, done⟩ := probed (pt := pt) (act := act) (s := final)
    (reach := { holding := statesIn final }) (ev := ev) fits
  have whole := eq.trans done
  unfold probe at whole
  unfold readHostAtom
  dsimp only
  rw [whole]

/-- A call's entry makes no access. -/
private theorem enters_still {t : CallTarget} {hs : List Held} {dest : Place} {resume : Option SourcePt}
    {mk : SourcePt → List Passed → SourcePt} {s after : Store} {acc evs : List RowEvent} {c : Control SourcePt}
    (ran : execRow r (asRun pt act (enterTarget mk t hs dest resume)) s acc = .ok after evs c) :
    s = after ∧ acc = evs ∧ ∃ args, passArgs t.params hs = .ok args := by
  have shape : (∃ why, enterTarget mk t hs dest resume = .outside why) ∨
      ((∃ c, enterTarget mk t hs dest resume = .finish c) ∧ ∃ args, passArgs t.params hs = .ok args) := by
    unfold enterTarget withPassed
    cases passArgs t.params hs with
    | error => exact .inl ⟨_, rfl⟩
    | ok args =>
      dsimp only
      repeat' first
        | exact .inl ⟨_, rfl⟩
        | exact .inr ⟨⟨_, rfl⟩, args, rfl⟩
        | split
  rcases shape with ⟨why, eq⟩ | ⟨⟨d, eq⟩, pass⟩
  · rw [eq] at ran
    unfold asRun at ran
    split at ran <;> cases ran
  · rw [eq] at ran
    unfold asRun at ran
    split at ran
    · cases d <;> cases ran <;> exact ⟨rfl, rfl, pass⟩
    · cases ran
      exact ⟨rfl, rfl, pass⟩

/-- Each operand of a call, with its own segment of the row's events. Where
that segment can be read again, the reader finds the value the row passed. -/
theorem operands_again (straight : r.redirect = []) {t : CallTarget} {as : List Tree} {first : List Held}
    {dest : Place} {resume : Option SourcePt} {mk : SourcePt → List Passed → SourcePt} {s after : Store}
    {acc evs : List RowEvent} {c : Control SourcePt}
    (ran : execRow r (asRun pt act (withAtoms prm src act scope fuel as fun hs =>
      enterTarget mk t (first ++ hs) dest resume)) s acc = .ok after evs c) :
    ∃ hs own, hs.length = as.length ∧ evs = acc ++ own ∧ Left s after own ∧
      execRow r (asRun pt act (enterTarget mk t (first ++ hs) dest resume)) after evs = .ok after evs c ∧
      ∀ (i : Nat) a h p, as[i]? = some a → hs[i]? = some h → t.params[first.length + i]? = some p →
        ∃ before pre mine post, own = pre ++ mine ++ post ∧ Left before after (mine ++ post) ∧
          (ReadAgain before after mine →
            readHostAtom prm src pt act scope fuel after p a = some (heldAs pt act h)) := by
  obtain ⟨_, names⟩ := asRun_renames pt act
  let marks : Nat → Held → Row SourcePt := fun i => match t.params[first.length + i]? with
    | some p => probe pt p
    | none => fun _ => .outside ""
  obtain ⟨hs, mid, own, len, rest, left, each⟩ :=
    atoms_replay straight names as marks (fun hs => enterTarget mk t (first ++ hs) dest resume) _ _ _ _ _ ran
  obtain ⟨rfl, rfl, args, pass⟩ := enters_still rest
  refine ⟨hs, own, len, rfl, left, rest, ?_⟩
  intro i a h p arg value param
  obtain ⟨before, pre, mine, post, eq, later, again⟩ := each i a h arg value
  refine ⟨before, pre, mine, post, eq, later, fun kept => ?_⟩
  have fits := passed_fits pass param (h := h) (by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact value)
  have mark : marks i = probe pt p := by
    simp only [marks, param]
  rw [mark] at again
  exact readHostAtom_of fits (again _ kept)

/-- Where the whole row read alone, the reader finds every operand. -/
theorem operands_read (straight : r.redirect = []) {t : CallTarget} {as : List Tree} {first : List Held}
    {dest : Place} {resume : Option SourcePt} {mk : SourcePt → List Passed → SourcePt} {s after : Store}
    {acc evs : List RowEvent} {c : Control SourcePt} (reads : ∀ e ∈ evs, e.IsRead)
    (ran : execRow r (asRun pt act (withAtoms prm src act scope fuel as fun hs =>
      enterTarget mk t (first ++ hs) dest resume)) s acc = .ok after evs c) :
    ∃ hs, hs.length = as.length ∧
      execRow r (asRun pt act (enterTarget mk t (first ++ hs) dest resume)) after evs = .ok after evs c ∧
      ∀ (i : Nat) a h p, as[i]? = some a → hs[i]? = some h → t.params[first.length + i]? = some p →
        readHostAtom prm src pt act scope fuel after p a = some (heldAs pt act h) := by
  obtain ⟨hs, own, len, rfl, _, enters, each⟩ := operands_again straight ran
  refine ⟨hs, len, enters, fun i a h p arg value param => ?_⟩
  obtain ⟨before, pre, mine, post, rfl, later, found⟩ := each i a h p arg value param
  have mine_ : ∀ e ∈ mine, e ∈ acc ++ (pre ++ mine ++ post) := fun e mem =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ mem))
  have post_ : ∀ e ∈ post, e ∈ acc ++ (pre ++ mine ++ post) := fun e mem =>
    List.mem_append_right _ (List.mem_append_right _ mem)
  have same := later.reads fun e mem => (List.mem_append.1 mem).elim (fun h => reads e (mine_ e h)) fun h =>
    reads e (post_ e h)
  exact found ⟨later.1, fun e mem => ⟨reads e (mine_ e mem), fun a _ _ => same a.place⟩⟩

/-- An execution that ends in a host call evaluated the operands of the call
the reader selects, or those after the target of an in-place update. -/
theorem HostEnters.ran {caller : String} {evaluates : Tree → List (String × String) → Nat → Prop}
    {row : Row SourcePt} (enters : HostEnters prm src act caller evaluates row) {s after : Store}
    {acc evs : List RowEvent} {c : Control SourcePt} (out : CallsOut c)
    (ran : execRow r (asRun pt act row) s acc = .ok after evs c) :
    (∃ e scope fuel t as dest resume, evaluates e scope fuel ∧ instanceOf? prm src caller none e = some (t, as) ∧
      execRow r (asRun pt act (withAtoms prm src act scope fuel as fun hs =>
        enterTarget (fun q _ => q) t hs dest resume)) s acc = .ok after evs c) ∨
    ∃ e scope fuel u a resume, evaluates e scope fuel ∧
      instanceOf? prm src caller none e = some (u.target, a :: u.rest) ∧
      updatedPlace? a = some (u.place, u.moves) ∧
      execRow r (asRun pt act (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume)) s acc =
        .ok after evs c := by
  cases enters with
  | apart none =>
    exfalso
    have moved : RowFinishes (fun c => ¬ CallsOut c) (asRun pt act row) := by
      unfold asRun
      split
      · refine MemberAt.row_finishes _ act ?_ none
        intro c quiet
        cases c <;> first | exact quiet | exact id
      · exact none
    exact own_execRow_finishes _ moved ran out
  | target at_ found => exact .inl ⟨_, _, _, _, _, _, _, at_, found, ran⟩
  | update at_ found place => exact .inr ⟨_, _, _, _, _, _, at_, found, place, ran⟩

end Call

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.operands_read
#print axioms Kernel.MemberEntry.HostEnters.ran
