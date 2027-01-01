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

/-- The place a row of the point names, as the strand there runs it. -/
def placeAs (pt : SourcePt) (act : ActId) : Place → Place :=
  match pt.caller with
  | some (.member w) => w.place act
  | _ => id

theorem asRun_renames (pt : SourcePt) (act : ActId) : Renames (asRun pt act) (placeAs pt act) := by
  unfold asRun placeAs
  split <;> exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The row reads places of one kind and takes places of another, and makes no
other access. -/
inductive Touches (R C : Place → Prop) : Row SourcePt → Prop
  | outside (why : String) : Touches R C (.outside why)
  | finish (c : Control SourcePt) : Touches R C (.finish c)
  | read (p : Place) (k : Held → Row SourcePt) : R p → (∀ h, Touches R C (k h)) → Touches R C (.read p k)
  | consume (p : Place) (k : Held → Row SourcePt) (mark : Bool) : C p → (∀ h, Touches R C (k h)) →
      Touches R C (.consume p k mark)

/-- The event is such an access, of the place under its name in the strand. -/
def Within (place : Place → Place) (R C : Place → Prop) (e : RowEvent) : Prop :=
  ∃ a v p, e = .access a v ∧ a.place = place p ∧ (a.kind = .read ∧ R p ∨ a.kind = .consume ∧ C p)

/-- A row that runs to its end passes a value to its continuation. Where its
accesses up to there can be read again, the probe comes to the same value in
the later store. They are among those of the probe. -/
def Replays (r : StrandReach) (T : Row SourcePt → Row SourcePt) (place : Place → Place)
    (k mark : Held → Row SourcePt) (row probe : Row SourcePt) : Prop :=
  ∀ s acc after evs c, execRow r (T row) s acc = .ok after evs c →
    ∃ h mid own, execRow r (T (k h)) mid (acc ++ own) = .ok after evs c ∧ Left s mid own ∧
      (∀ R C, Touches R C probe → ∀ e ∈ own, Within place R C e) ∧
      ∀ final, ReadAgain s final own → ∀ acc', ∃ ev,
        execRow { holding := statesIn final } (T probe) final acc' =
          execRow { holding := statesIn final } (T (mark h)) final ev

section Operand

variable {r : StrandReach} {T : Row SourcePt → Row SourcePt} {place : Place → Place}
  {k mark : Held → Row SourcePt}

theorem replays_operands (straight : r.redirect = []) (names : Renames T place) :
    OperandRelation (Replays r T place k mark) where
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
      obtain ⟨h, mid, own, rest, left, within, again⟩ := ih v _ _ _ _ _ ran
      refine ⟨h, mid, .access { kind := .read, place := place p } none :: own, ?_, ?_, ?_, ?_⟩
      · rw [List.append_assoc] at rest
        exact rest
      · exact ⟨left.1, fun q apart => left.2 q fun a v mem => apart a v (List.mem_cons_of_mem _ mem)⟩
      · intro R C touches e mem
        cases touches with
        | read _ _ here more =>
          rcases List.mem_cons.1 mem with rfl | mem
          · exact ⟨_, _, p, rfl, rfl, .inl ⟨rfl, here⟩⟩
          · exact within R C (more v) e mem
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
      obtain ⟨h, mid, own, rest, left, within, _⟩ := ih v _ _ _ _ _ ran
      refine ⟨h, mid, .access { kind := .consume, place := place p, updateTarget := m } (if m then some v else none) :: own,
        ?_, ?_, ?_, ?_⟩
      · rw [List.append_assoc] at rest
        exact rest
      · refine ⟨left.1.trans (FrameStep.put_acts put), fun q apart => ?_⟩
        refine (left.2 q fun a v mem => apart a v (List.mem_cons_of_mem _ mem)).trans ?_
        exact StateProof.get?_put_apart put (apart _ _ List.mem_cons_self fun h => nomatch (show AccessKind.consume = .read from h))
      · intro R C touches e mem
        cases touches with
        | consume _ _ _ here more =>
          rcases List.mem_cons.1 mem with rfl | mem
          · exact ⟨_, _, p, rfl, rfl, .inr ⟨rfl, here⟩⟩
          · exact within R C (more v) e mem
      · intro final kept
        have bad : AccessKind.consume = .read := (kept.2 _ List.mem_cons_self).1
        cases bad
    · cases ran

theorem replays_here (h : Held) : Replays r T place k mark (k h) (mark h) := fun s acc _ _ _ ran =>
  ⟨h, s, [], by rw [List.append_nil]; exact ran, .refl s, fun _ _ _ _ none_ => absurd none_ List.not_mem_nil,
    fun _ _ acc' => ⟨acc', rfl⟩⟩

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

/-- Each operand of a list has its own segment of the row's events. Where
that can be read again, a probe of the operand alone gives the value the row
found. Each event is of one of the segments. -/
theorem atoms_replay (straight : r.redirect = []) (names : Renames T place) :
    ∀ (as : List Tree) (marks : Nat → Held → Row SourcePt) (K : List Held → Row SourcePt) (s : Store)
      (acc : List RowEvent) (after : Store) (evs : List RowEvent) (c : Control SourcePt),
      execRow r (T (withAtoms prm src act scope fuel as K)) s acc = .ok after evs c →
      ∃ hs mid own, hs.length = as.length ∧ execRow r (T (K hs)) mid (acc ++ own) = .ok after evs c ∧
        Left s mid own ∧
        (∀ e ∈ own, ∃ (i : Nat) (a : Tree), as[i]? = some a ∧
          ∀ R C, Touches R C (withAtom prm src act scope fuel a (marks i)) → Within place R C e) ∧
        ∀ (i : Nat) a h, as[i]? = some a → hs[i]? = some h →
          ∃ before pre mine post, own = pre ++ mine ++ post ∧ Left before mid (mine ++ post) ∧
            (∀ R C, Touches R C (withAtom prm src act scope fuel a (marks i)) → ∀ e ∈ mine, Within place R C e) ∧
            ∀ final, ReadAgain before final mine → ∀ acc', ∃ ev,
              execRow { holding := statesIn final } (T (withAtom prm src act scope fuel a (marks i))) final acc' =
                execRow { holding := statesIn final } (T (marks i h)) final ev
  | [], _, _, s, _, _, _, _, ran =>
    ⟨[], s, [], rfl, by rw [List.append_nil]; exact ran, .refl s,
      fun _ none_ => absurd none_ List.not_mem_nil, fun _ _ _ none_ => by simp at none_⟩
  | a :: as, marks, K, s, acc, after, evs, c, ran => by
    rw [withAtoms] at ran
    obtain ⟨h, t, mine, next, left, within, again⟩ :=
      ((replays_operands (k := fun v => withAtoms prm src act scope fuel as fun vs => K (v :: vs)) (mark := marks 0)
        straight names).operands prm src act scope fuel).1 a _ _ (fun h => replays_here h) _ _ _ _ _ ran
    obtain ⟨hs, mid, own, len, rest, left', whose, each⟩ :=
      atoms_replay straight names as (fun i => marks (i + 1)) (fun vs => K (h :: vs)) _ _ _ _ _ next
    refine ⟨h :: hs, mid, mine ++ own, by rw [List.length_cons, List.length_cons, len], ?_, left.append left', ?_, ?_⟩
    · rw [← List.append_assoc]
      exact rest
    · intro e mem
      rcases List.mem_append.1 mem with mem | mem
      · exact ⟨0, a, rfl, fun R C touches => within R C touches e mem⟩
      · obtain ⟨i, b, at_, touches⟩ := whose e mem
        exact ⟨i + 1, b, at_, touches⟩
    · intro i a' h' arg value
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at arg value
        cases arg
        cases value
        exact ⟨s, [], mine, own, rfl, left.append left', within, again⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at arg value
        obtain ⟨before, pre, part, post, eq, later, inside, found⟩ := each i a' h' arg value
        exact ⟨before, mine ++ pre, part, post, by rw [eq]; simp only [List.append_assoc], later, inside, found⟩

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

/-- The evaluation of the atom reads places of one kind and takes places of
another, whatever the row does after it. -/
def AtomTouches (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)
    (R C : Place → Prop) (a : Tree) : Prop :=
  ∀ k : Held → Row SourcePt, (∀ h, Touches R C (k h)) → Touches R C (withAtom prm src act scope fuel a k)

private theorem probe_touches {R C : Place → Prop} (p : String × PassMode) (h : Held) : Touches R C (probe pt p h) := by
  unfold probe withPassed
  split
  · exact .finish _
  · exact .outside _

/-- Each operand of a call that takes nothing, and reads nothing an operand of
the call takes, is found again by the reader. -/
theorem operands_kept (straight : r.redirect = []) {t : CallTarget} {as : List Tree}
    {dest : Place} {resume : Option SourcePt} {mk : SourcePt → List Passed → SourcePt} {s after : Store}
    {acc evs : List RowEvent} {c : Control SourcePt}
    (ran : execRow r (asRun pt act (withAtoms prm src act scope fuel as fun hs =>
      enterTarget mk t hs dest resume)) s acc = .ok after evs c) :
    ∃ hs args, hs.length = as.length ∧ passArgs t.params hs = .ok args ∧
      execRow r (asRun pt act (enterTarget mk t hs dest resume)) after evs = .ok after evs c ∧
      ∀ (i : Nat) a h p, as[i]? = some a → hs[i]? = some h → t.params[i]? = some p →
        ∀ R : Place → Prop, AtomTouches prm src act scope fuel R (fun _ => False) a →
        (∀ b ∈ as, ∃ R' C, AtomTouches prm src act scope fuel R' C b ∧
          ∀ q q', R q → C q' → (placeAs pt act q').overlaps (placeAs pt act q) = false) →
        readHostAtom prm src pt act scope fuel after p a = some (heldAs pt act h) := by
  let marks : Nat → Held → Row SourcePt := fun i => match t.params[i]? with
    | some p => probe pt p
    | none => fun _ => .outside ""
  have marked : ∀ R C i h, Touches R C (marks i h) := by
    intro R C i h
    simp only [marks]
    split
    · exact probe_touches _ _
    · exact .outside _
  obtain ⟨hs, mid, own, len, rest, left, whose, each⟩ :=
    atoms_replay straight (asRun_renames pt act) as marks (fun hs => enterTarget mk t hs dest resume) _ _ _ _ _ ran
  obtain ⟨rfl, rfl, args, pass⟩ := enters_still rest
  refine ⟨hs, args, len, pass, rest, ?_⟩
  intro i a h p arg value param R reads others
  obtain ⟨before, pre, mine, post, eq, later, inside, again⟩ := each i a h arg value
  have mark : marks i = probe pt p := by
    simp only [marks, param]
  rw [mark] at again
  refine readHostAtom_of (passed_fits pass param value) (again _ ⟨later.1, fun e mem => ?_⟩)
  obtain ⟨d, w, q, rfl, at_, kind⟩ := inside R _ (reads _ fun h => marked _ _ i h) e mem
  rcases kind with ⟨read, here⟩ | ⟨_, no⟩
  · refine ⟨read, fun d' w' same => ?_⟩
    cases same
    refine later.2 _ fun b v there other => ?_
    obtain ⟨j, atom, listed, touches⟩ := whose _ (by
      rw [eq, List.append_assoc]
      exact List.mem_append_right _ there)
    obtain ⟨R', C, makes, apart⟩ := others atom (List.mem_of_getElem? listed)
    obtain ⟨b', v', q', is, place, kind⟩ := touches R' C (makes _ fun h => marked _ _ j h)
    cases is
    rcases kind with ⟨read', _⟩ | ⟨_, takes⟩
    · exact absurd read' other
    · rw [place, at_]
      exact apart q q' here takes
  · exact no.elim

/-- An execution that ends in a host call evaluated the operands of the call
the reader selects, or those after the target of an in-place update. -/
theorem HostEnters.ran {caller : String} {evaluates : Tree → List (String × String) → Nat → Prop}
    {updates : Tree → Prop} {row : Row SourcePt} (enters : HostEnters prm src act caller evaluates updates row) {s after : Store}
    {acc evs : List RowEvent} {c : Control SourcePt} (out : CallsOut c)
    (ran : execRow r (asRun pt act row) s acc = .ok after evs c) :
    (∃ e scope fuel t as dest resume, evaluates e scope fuel ∧ instanceOf? prm src caller none e = some (t, as) ∧
      execRow r (asRun pt act (withAtoms prm src act scope fuel as fun hs =>
        enterTarget (fun q _ => q) t hs dest resume)) s acc = .ok after evs c) ∨
    ∃ s' e scope fuel u a resume, evaluates e scope fuel ∧ updates s' ∧ targetUpdateOf? prm src caller s' = some u ∧
      instanceOf? prm src caller none e = some (u.target, a :: u.rest) ∧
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
  | update at_ of_ updated found => exact .inr ⟨_, _, _, _, _, _, _, at_, of_, updated, found, ran⟩

end Call

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.operands_kept
#print axioms Kernel.MemberEntry.HostEnters.ran
