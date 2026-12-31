module

public import Whitefoot.DescribeProof.Forms.Eaten
public import Whitefoot.DescribeProof.Forms.MovedRead

/-!
# The operands of a row that moved a part (part L8, #2122)

A row that moves a part of an owner leaves the owner without it at once, while
its acts read the part and end the owner after the last operand. In between
the row and its acts stand at two stores (`Ahead`). An operand evaluated there
takes its acts as one at one store does: `does_ahead_atom` and
`does_ahead_place` are `does_expr` and `does_place` for such a row,
`does_ahead_declare` is `does_write` for the binding that holds an operand, and
`does_ahead_moved` moves a part out of its owner.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof DescribeProof.Formed

section Trace

variable {P : Type} {m : Machine P} {s : StrandId}

theorem rowTrace_append (recording : m.record = true) (acc es : List RowEvent) :
    tracedBy m s (acc ++ es) = Creation.appendEvents (tracedBy m s acc) s (m.originOf s) (es.map RowEvent.toEvKind) := by
  unfold tracedBy Machine.emit
  rw [ite_eq_left recording, ite_eq_left recording]
  apply Array.ext'
  simp [Creation.appendEvents]

/-- A row that made no write so far made no claim. -/
theorem unclaimed {r : StrandReach} {x y : Row P} {t u : Store} {es : List RowEvent} (path : RowPrefix r x t y u es)
    (plain : ∀ e ∈ es, ∃ c v, e = .access c v ∧ c.kind ≠ .write) :
    ∀ b w, RowEvent.access b (some w) ∈ es → b.claim = true → w.targets = none := by
  induction path with
  | entry => exact fun _ _ mem => nomatch mem
  | step _ move ih =>
    intro b w mem claim
    rcases List.mem_append.1 mem with old | new
    · exact ih (fun e mem => plain e (List.mem_append_left _ mem)) b w old claim
    · obtain ⟨c, v, eq, kind⟩ := plain _ mem
      cases eq
      cases move with
      | read ha _ _ => cases List.mem_singleton.1 new
      | consume ha _ _ _ =>
        obtain ⟨rfl, _⟩ := RowEvent.access.inj (List.mem_singleton.1 new)
        rw [ha] at claim
        cases claim
      | write ha _ _ =>
        rcases ofWrite_mem new with eq | ⟨_, eq⟩
        · obtain ⟨rfl, _⟩ := RowEvent.access.inj eq
          exact absurd (by rw [ha]) kind
        · cases eq
      | claim ha _ _ _ _ =>
        obtain ⟨rfl, _⟩ := RowEvent.access.inj (List.mem_singleton.1 new)
        exact absurd (by rw [ha]) kind

end Trace

section Moving

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done acts : List (Act (R.setting src))} {a b : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
  {written : Tree → Tree} {taken : List Place} {acc : List RowEvent} {s0 : Store}
  {Post : Store → List RowEvent → Control SourcePt → Prop}

/-- A strand stands at a row, and the statement `stmt` is read there with `rd`
and `fuel`, `written` giving the tree the source wrote for one of its trees.
Unlike `AtRow` it says nothing of the edges: those of a statement that moves a
part are not `stmtEdges` of it. -/
structure AtReads (R : Reader) (src : SourceProgram) (env : Env) (entryStart : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (st0 : State (R.setting src))
    (strand : Strand SourcePt) (fn : SourceFn) (stmt : Tree) (rd : ActReads (R.setting src)) (fuel : Nat)
    (written : Tree → Tree) : Prop where
  ordinary : (R.code src).preparationNames f.point = none
  ready : Ready m s f
  at_ : m.strand? s = some strand
  fn_ : (R.source src).fn? f.point.fn = some fn
  plain : strand.reach.redirect = []
  laws : StateLaws (R.setting src)
  wellFormed : st0.WellFormed = true
  formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
    st0.actsFormed acts = true
  expressions : ExpressionsTake R src env entryStart m prior
  writes : WritesTake R src env entryStart m prior
  reads : (stmt, rd, fuel, f.point.pos, written) ∈
    rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point

theorem AtRow.atReads {pt : SourcePt} {pi : PosInfo}
    (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written) :
    AtReads R src env entryStart m prior s f st0 strand fn pi.stmt rd fuel written where
  ordinary := row.ordinary
  ready := row.ready
  at_ := row.at_
  fn_ := row.fn_
  plain := row.plain
  laws := row.laws
  wellFormed := row.wellFormed
  formed := row.formed
  expressions := row.expressions
  writes := row.writes
  reads := row.reads

/-- What the acts of an operand leave of the references an arrival part of the
way holds. -/
theorem AtReads.comes (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {out : SValuation → Prop}
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ acts))
    (eating : Eating acts) (more : ActsTaken (R.setting src) (st0.applyAll done) acts a b held out) :
    Comes (st0.applyAll done) a ((st0.applyAll done).applyAll acts) b := by
  obtain ⟨after, listed⟩ := edge
  have formed := row.formed _ after listed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have admits := acts_covered row.laws along.taken row.wellFormed formed.1 along.admits
  exact acts_comes row.laws more admits.1 formed.2 admits.2 eating

/-- The acts of an operand place no root. -/
theorem AtReads.kept (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {out : SValuation → Prop}
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ acts))
    (eating : Eating acts) (more : ActsTaken (R.setting src) (st0.applyAll done) acts a b held out) (r : String) :
    b.place r = a.place r := by
  obtain ⟨after, listed⟩ := edge
  have formed := row.formed _ after listed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have admits := acts_covered row.laws along.taken row.wellFormed formed.1 along.admits
  exact (acts_keep row.laws more admits.1 formed.2 admits.2).2.2 r (unplaced_eating eating r)

/-- An operand evaluated from both stores leaves the row ahead of its acts by
the same places. -/
theorem Ahead.walk (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) (recording : m.record = true)
    {start next : Row SourcePt} {events : List RowEvent} {s1 : Store} {out : SValuation → Prop}
    (h : Ahead R src m s f st0 strand start acc done a taken s0) (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ acts)) (eating : Eating acts)
    (more : ActsTaken (R.setting src) (st0.applyAll done) acts a b held out)
    (valid : ValidWith m s f.readAct (acc ++ events) ((st0.applyAll done).applyAll acts) b)
    (to : RowPrefix strand.reach start s0 next s1 events) (holed : Holed taken s1 b.store)
    (eats : Eats taken a.store b.store events) :
    Ahead R src m s f st0 strand next (acc ++ events) (done ++ acts) b taken s1 where
  path := prefix_after h.path to
  holed := holed
  eaten := fun q mem => by
    obtain ⟨part, x, v, inside, kind, eq⟩ := h.eaten q mem
    exact ⟨part, x, v, List.mem_append_left _ inside, kind, eq⟩
  owned := fun q mem => by
    rw [eats.kept q mem]
    exact h.owned q mem
  rooted := by
    obtain ⟨after, listed⟩ := edge
    have formed := row.formed _ after listed
    rw [actsFormed_append, Bool.and_eq_true] at formed
    have admits := acts_covered row.laws along.taken row.wellFormed formed.1 along.admits
    obtain ⟨_, _, places⟩ := acts_keep row.laws more admits.1 formed.2 admits.2
    intro q mem
    obtain ⟨r, inside, p, at_, same⟩ := h.rooted q mem
    obtain ⟨r', inside', eq⟩ := acts_roots row.laws admits.1 formed.2 eating inside
    refine ⟨r', by rw [State.applyAll_append]; exact inside', p, ?_, same⟩
    rw [eq, places _ (unplaced_eating eating _)]
    exact at_
  placed := by
    intro r mem q at_ held got refers
    rw [State.applyAll_append] at mem
    obtain ⟨⟨r', mem', eq⟩, at', got', _⟩ := row.comes along edge eating more r mem q at_ held got refers
    rw [← eq]
    exact h.placed r' mem' q (by rw [eq]; exact at') held got' refers
  valid := by
    rw [State.applyAll_append]
    exact valid
  logged := by
    rw [rowTrace_append recording]
    refine h.logged.upto to (unclaimed to fun e mem => ?_)
    obtain ⟨c, v, eq, read | ⟨consume, _⟩⟩ := eats.records e mem
    · exact ⟨c, v, eq, by rw [read]; exact fun no => nomatch no⟩
    · exact ⟨c, v, eq, by rw [consume]; exact fun no => nomatch no⟩
  exact := by
    intro r mem q at_ held got refers valid
    rw [State.applyAll_append] at mem
    obtain ⟨⟨r', mem', eq⟩, at', got', kept⟩ := row.comes along edge eating more r mem q at_ held got refers
    obtain ⟨valid', spared⟩ := kept valid
    rcases h.exact r' mem' q (by rw [eq]; exact at') held got' refers valid' with old | ended
    · refine .inl ?_
      obtain ⟨i, last⟩ := h.last got' refers
      refine (valid_over recording events acc old last fun e mem => ?_).1
      obtain ⟨c, v, eq, read | ⟨consume, had, gone⟩⟩ := eats.records e mem
      · exact ⟨c, v, eq, .inl read⟩
      · exact ⟨c, v, eq, .inr ⟨consume, spared _ had gone⟩⟩
    · exact .inr ended

/-- An atom of the statement, evaluated by a row that is ahead of its acts. A
direct borrow is of a place in the row's store, or what the row does with the
reference meets the conclusion as it is. -/
theorem does_ahead_atom (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (recording : m.record = true)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store) {ak : List Tree}
    (inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written (atomExpr (.node "atom" ak))) {name x : String}
    (gives : atomActs rd name fuel (.node "atom" ak) = some (acts, x))
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ acts))
    {k : Held → Row SourcePt}
    (ahead : Ahead R src m s f st0 strand
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) k) acc done a taken s0)
    (present : borrowedOutright (atomExpr (.node "atom" ak)) ≠ none → ∀ p keys u acc,
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (k (.ref p keys)) u acc →
        u.borrowedThere p = true ∨ Does strand.reach Post (R.SiteReached src) (k (.ref p keys)) u acc)
    (rest : ∀ h b out s1 acc, Along R src m prior s f st0 inputs (done ++ acts) b out →
      Ahead R src m s f st0 strand (k h) acc (done ++ acts) b taken s1 → (∀ r, b.place r = a.place r) →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        contentIn (evalAll (R.setting src) v (st0.applyAll (done ++ acts))) ((st0.applyAll (done ++ acts)).canon x) =
          some h ∧ ((rd.exprTy (atomExpr (.node "atom" ak))).isSome = true →
            ValueTyped (st0.applyAll (done ++ acts)) v x)) →
      Does strand.reach Post (R.SiteReached src) (k h) s1 acc) :
    Does strand.reach Post (R.SiteReached src)
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) k) s0 acc := by
  have same : withExpr (Q := SourcePt) (R.params src) (R.source src) f.readAct rd.names fuel
        (atomExpr (.node "atom" ak)) =
      withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) := by
    funext k
    simp only [withExpr, atomExpr, Tree.kids]
  have gives' : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name
      (atomExpr (.node "atom" ak)) = some (acts, x) := by
    simp only [exprActs, atomExpr, Tree.kids]
    exact gives
  obtain ⟨fin, walk, _⟩ := ends_atom (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    f.readAct rd.names fuel (.node "atom" ak) a.store
  obtain ⟨node, walks⟩ := row.expressions.values s f strand row.ready row.at_ fn row.fn_ stmt rd fuel f.point.pos written
    row.reads _ inside origin name acts x gives' _ a held acc (along.inRow ahead.valid edge)
  have ends := fun target : BorrowAtEnd (atomExpr (.node "atom" ak)) fin =>
    walked along (DescribeProof.Formed.expr_rootless gives') edge (fun ne => absurd rfl ne)
      (walks row.ordinary ⟨k, s0, by rw [same]; exact ahead.path, ahead.holed.complete⟩ fin (by rw [same]; exact walk) target)
  rcases beside_atom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) ahead.holed
      (ahead.clear apart) walk acc with ⟨why, run, owner⟩ | ⟨s1, t', events, h, eq, to, run, holed, eats⟩
  · refine ⟨fun _ _ _ eq => ?_, fun why' eq own => ?_⟩
    · rw [run] at eq
      cases eq
    · rw [run] at eq
      cases eq
      exact (ends (by rw [owner own]; intro _ _ _ _ _ no; cases no)).2 _ (owner own) own
  · by_cases target : BorrowAtEnd (atomExpr (.node "atom" ak)) fin
    rotate_left
    · refine Classical.byContradiction fun fails => target ?_
      intro borrow t2 es p keys gives_
      rw [eq] at gives_
      cases gives_
      rcases present borrow p keys _ _ (prefix_after ahead.path to) with here | done
      · exact holed.remain p here
      · refine absurd ?_ fails
        unfold Does
        rw [run]
        exact done
    obtain ⟨b, out, along', more, store, left, says⟩ := (ends target).1 t' events h eq
    subst store
    have left : ValidOn m s f.readAct acc events (st0.applyAll done) a ((st0.applyAll done).applyAll acts) b := left
    have goes := rest h b out s1 (acc ++ events) along'
      (ahead.walk row recording along edge (atom_eats gives) more left.1 to holed eats)
      (row.kept along edge (atom_eats gives) more)
      (by
        simp only [State.applyAll_append] at says ⊢
        intro v holds covers
        obtain ⟨here, typed⟩ := says v holds covers
        refine ⟨here, fun given => ?_⟩
        obtain ⟨t, given⟩ := Option.isSome_iff_exists.1 given
        exact (valued_at here (node t given) (typed t given)).2)
    unfold Does
    rw [run]
    exact goes

/-- A place of the statement walked with the fuel `n` takes its acts. It is what
`ExpressionsTake.places` says of one amount of fuel. A place inside an atom is
walked with less than the statement is read with. -/
def PlacesAt (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt) (fn : SourceFn) (rd : ActReads (R.setting src))
    (written : Tree → Tree) (n : Nat) : Prop :=
  ∀ p, p.prod = "place" → Walked fn f.point.pos written p → ∀ name acts at_,
    placeActs rd name n p = some (acts, at_) →
    ∀ later st a held acc, InRow R src m prior s f acc (acts ++ later) st a held →
    (∃ k s0, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withPlace (R.params src) (R.source src) f.readAct rd.names n p k) s0 acc ∧ KeepsComplete s0 a.store) →
    ∀ fin : WalkEnd KeyedPlace, Walks (Q := SourcePt) strand.reach a.store
        (withPlace (R.params src) (R.source src) f.readAct rd.names n p) fin →
      WalkTaken st acts a held (fun events a1 => ValidOn m s f.readAct acc events st a (st.applyAll acts) a1)
        (fun a1 v place => a1.store.placeExists place.place = true → at_.InUse (st.applyAll acts) later →
          at_.Reads (st.applyAll acts) a1 v place) at_.paths fin

theorem AtReads.placesAt (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {n : Nat}
    (origins : ∀ p, Walked fn f.point.pos written p → RowOrigin R src f fn rd f.point.pos written p)
    (le : n ≤ fuel) : PlacesAt R src m prior s f strand fn rd written n :=
  fun p place inside => row.expressions.places s f strand row.ordinary row.ready row.at_ fn row.fn_ stmt rd fuel f.point.pos
    written row.reads n le p place inside (origins p inside)

/-- A place of the statement, found by a row that is ahead of its acts. -/
theorem does_ahead_place (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (recording : m.record = true)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store) {n : Nat}
    (places : PlacesAt R src m prior s f strand fn rd written n) {p : Tree}
    (inside : Walked fn f.point.pos written p) (place : p.prod = "place") {name : String} {q : PlaceAt}
    (gives : placeActs rd name n p = some (acts, q)) (along : Along R src m prior s f st0 inputs done a held)
    {later : List (Act (R.setting src))} (edge : OnEdge R src f st0 (done ++ acts ++ later))
    (uses : q.paths ≠ [] → ∃ act path, path ∈ q.paths ∧ act.place? = some path ∧
      OnEdge R src f st0 (done ++ acts ++ [act]))
    {k : KeyedPlace → Row SourcePt}
    (ahead : Ahead R src m s f st0 strand
      (withPlace (R.params src) (R.source src) f.readAct rd.names n p k) acc done a taken s0)
    (rest : ∀ h b out s1 acc, Along R src m prior s f st0 inputs (done ++ acts) b out →
      Ahead R src m s f st0 strand (k h) acc (done ++ acts) b taken s1 → (∀ r, b.place r = a.place r) →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        b.store.placeExists h.place = true → q.InUse (st0.applyAll (done ++ acts)) later →
          q.Reads (st0.applyAll (done ++ acts)) b v h) →
      Does strand.reach Post (R.SiteReached src) (k h) s1 acc) :
    Does strand.reach Post (R.SiteReached src)
      (withPlace (R.params src) (R.source src) f.readAct rd.names n p k) s0 acc := by
  obtain ⟨fin, walk, _⟩ := ends_place (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    f.readAct rd.names n p a.store
  obtain ⟨value, stop⟩ := walked along (DescribeProof.Formed.place_rootless gives) edge.before uses
    (places p place inside name acts q gives later _ a held acc
      (along.inRow (acts := acts ++ later) ahead.valid (by rw [← List.append_assoc]; exact edge))
      ⟨k, s0, ahead.path, ahead.holed.complete⟩ fin walk)
  rcases beside_place (R.params src) (R.source src) f.readAct rd.names n p ahead.holed (ahead.clear apart) walk acc
    with ⟨why, run, owner⟩ | ⟨s1, t', events, h, eq, to, run, holed, eats⟩
  · refine ⟨fun _ _ _ eq => ?_, fun why' eq own => ?_⟩
    · rw [run] at eq
      cases eq
    · rw [run] at eq
      cases eq
      exact stop _ (owner own) own
  · obtain ⟨b, out, along', more, store, left, says⟩ := value t' events h eq
    subst store
    have left : ValidOn m s f.readAct acc events (st0.applyAll done) a ((st0.applyAll done).applyAll acts) b := left
    have goes := rest h b out s1 (acc ++ events) along'
      (ahead.walk row recording along edge.before ((walks_eat rd n).place name p _ gives) more left.1 to
        holed eats) (row.kept along edge.before ((walks_eat rd n).place name p _ gives) more)
      (by simpa only [State.applyAll_append] using says)
    unfold Does
    rw [run]
    exact goes

/-- A write to a binding whose place was no root's: the row binds an operand it
holds, as the acts declare it. -/
theorem does_ahead_declare (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (recording : m.record = true) {y root x ver : String} {h : Held} {next : Row SourcePt}
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [.declare y root x ver]))
    (written : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      WrittenAt (st0.applyAll done) v a (Place.binding f.readAct root) (some h) (.declare y root x ver) ∧
        WriteStands (st0.applyAll done) v a (.declare y root x ver))
    (ahead : Ahead R src m s f st0 strand (.write (Place.binding f.readAct root) h next) acc done a taken s0)
    (rest : ∀ b out s1 acc, Along R src m prior s f st0 inputs (done ++ [.declare y root x ver]) b out →
      Ahead R src m s f st0 strand next acc (done ++ [.declare y root x ver]) b taken s1 → b.place = a.place →
      Does strand.reach Post (R.SiteReached src) next s1 acc) :
    Does strand.reach Post (R.SiteReached src) (.write (Place.binding f.readAct root) h next) s0 acc := by
  have same : (Place.binding f.readAct root).redirectBy strand.reach.redirect = Place.binding f.readAct root := by
    rw [row.plain]
    rfl
  have put : ∀ t : Store, t.put (Place.binding f.readAct root) (some h) =
      some (t.setRoot (.binding f.readAct root) (some h)) := fun _ => rfl
  cases hd : ({ kind := .write, place := Place.binding f.readAct root } : Access).defined s0
      strand.reach.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · rw [← RowResult.stuck.inj eq, ownership_owns.2.2.2] at owner
      cases owner
  | true =>
    have move : RowAdvance strand.reach (.write (Place.binding f.readAct root) h next) s0
        { kind := .write, place := Place.binding f.readAct root }
        (RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root } (Place.binding f.readAct root) h) next
        (s0.setRoot (.binding f.readAct root) (some h)) := .write (by rw [same]) hd (put s0)
    obtain ⟨b, out, more, store, placed, left⟩ := row.writes.takes s f strand row.ready row.at_ _ (st0.applyAll done) a
      held acc (along.inRow ahead.valid edge) trivial (Place.binding f.readAct root) (some h) _ written
      (fun no => nomatch no) (put a.store)
    obtain ⟨after, listed⟩ := edge
    have formed := row.formed _ after listed
    rw [actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨_, v, holds, covers⟩ := acts_covered row.laws along.taken row.wellFormed formed.1 along.admits
    have at_ : a.place root = some (Place.binding f.readAct root) := (written v holds covers).1.2.1
    have fresh : FreshPlacement (st0.applyAll done) a (Place.binding f.readAct root) ∧
        historyAfter (st0.applyAll done) a b (Place.binding f.readAct root) (some h)
          (.write (Place.binding f.readAct root)) = true := by
      obtain ⟨batch, _, p, place', put', _, _, _, _, fresh, _, hist⟩ := prepare_one more v holds covers
      rw [placed, at_] at place'
      cases place'
      rw [store] at put'
      have value := congrArg (·.bind fun t => t.root? (.binding f.readAct root)) put'
      rw [show a.store.put (Place.binding f.readAct root) _ = some (a.store.setRoot (.binding f.readAct root) _) from rfl]
        at value
      simp only [Option.bind_some, Store.root?_setRoot_self] at value
      rw [value] at hist
      exact ⟨fresh, hist.1⟩
    obtain ⟨fresh, hist⟩ := fresh
    have off : ∀ r ∈ (st0.applyAll done).roots, ∀ q, a.place r.1 = some q → q.root ≠ .binding f.readAct root := by
      intro r mem q at_ same
      have no := fresh r mem q at_
      simp [Place.overlaps, Place.covers, Place.binding, same] at no
    have apart : ∀ q ∈ taken, q.root ≠ .binding f.readAct root := by
      intro q mem
      obtain ⟨r, inside, p, at_, same⟩ := ahead.rooted q mem
      rw [← same]
      exact off r inside p at_
    have holed : Holed taken (s0.setRoot (.binding f.readAct root) (some h)) b.store := by
      have closed := ahead.holed.close (.binding f.readAct root) (some h)
      rw [List.filter_eq_self.2 fun q mem => by simp [apart q mem]] at closed
      rw [store]
      exact closed
    have kept : ∀ q : Place, q.root ≠ .binding f.readAct root → b.store.get? q = a.store.get? q := by
      intro q ne
      rw [store]
      exact Store.get?_setRoot_other _ _ ne
    have trace : tracedBy m s (acc ++ RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root }
          (Place.binding f.readAct root) h) = Creation.appendEvents (tracedBy m s acc) s (m.originOf s)
        ((RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root } (Place.binding f.readAct root) h).map
          RowEvent.toEvKind) := rowTrace_append recording _ _
    have valid := left _ (Or.inl ⟨_, _, _, _, ahead.path, move⟩)
      (by rw [← store]; exact holed.references _ _)
    have goes := rest b out _ (acc ++ RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root }
        (Place.binding f.readAct root) h) (along.step more fun _ => placed)
      { path := .step ahead.path move
        holed := holed
        eaten := fun q mem => by
          obtain ⟨part, x, v, inside, kind, eq⟩ := ahead.eaten q mem
          exact ⟨part, x, v, List.mem_append_left _ inside, kind, eq⟩
        owned := fun q mem => by
          rw [kept q (apart q mem)]
          exact ahead.owned q mem
        rooted := fun q mem => by
          obtain ⟨r, inside, p, at_, same⟩ := ahead.rooted q mem
          obtain ⟨r', inside', eq⟩ := declare_keeps (y := y) (root := root) (x := x) (ver := ver) inside
          refine ⟨r', by rw [State.applyAll_append]; exact inside', p, ?_, same⟩
          rw [placed, eq]
          exact at_
        placed := by
          intro r mem q at' held' got refers
          rw [placed] at at'
          rw [State.applyAll_append] at mem
          rcases declare_roots (st0.applyAll done) y root x ver r mem with new | old
          · rw [new, at_] at at'
            cases at'
            rw [new]
            rfl
          · rw [kept q (off r old q at')] at got
            exact ahead.placed r old q at' held' got refers
        valid := by
          rw [State.applyAll_append]
          exact valid.1
        logged := by
          rw [trace]
          exact ahead.logged.write (put s0)
        exact := by
          intro r mem q at' held' got refers now
          rw [placed] at at'
          rw [State.applyAll_append] at mem
          have here : r.1 = root → Kernel.refValid (tracedBy m s (acc ++
              RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root } (Place.binding f.readAct root) h))
                q.root = true := by
            intro new
            rw [new, at_] at at'
            cases at'
            have eq : h = held' := by
              rw [store] at got
              have got : (a.store.setRoot (.binding f.readAct root) (some h)).root? (.binding f.readAct root) =
                some held' := got
              rw [Store.root?_setRoot_self] at got
              exact Option.some.inj got
            subst eq
            rw [trace]
            cases targets : h.targets with
            | none => simp [targets] at refers
            | some ts =>
              simp only [RowEvent.ofWrite, Place.binding, targets, List.map_cons, List.map_nil, RowEvent.toEvKind,
                Creation.append_cons, Creation.append_nil]
              exact refValid_push_bind _ _ rfl
          rcases declare_roots (st0.applyAll done) y root x ver r mem with new | old
          · exact .inl (here new)
          · have ne := off r old q at'
            rw [kept q ne] at got
            have hist := hist
            simp only [historyAfter, validAfter, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true,
              beq_iff_eq] at hist
            rcases hist.1 r old q at' with same | kept'
            · exact (ne (by rw [same]; rfl)).elim
            rcases kept' held' got with none_ | kept'
            · rw [none_] at refers
              cases refers
            rw [kept', Bool.and_eq_true] at now
            rcases ahead.exact r old q at' held' got refers now.1 with valid | ended
            · refine .inl ?_
              rw [trace, valid_after_written rfl rfl s _ (held := held') (Ne.symm ne) fun _ => ahead.last got refers,
                valid, now.2]
              rfl
            · exact .inr ended }
      placed
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, put] at eq
    · exact goes.1 t' events c eq
    · exact goes.2 why eq

/-- Acts that give the state no other root, and the arrival nothing, leave the
row where it was. -/
theorem Ahead.still {row : Row SourcePt} {more : List (Act (R.setting src))}
    (h : Ahead R src m s f st0 strand row acc done a taken s0)
    (roots : (st0.applyAll (done ++ more)).roots = (st0.applyAll done).roots) :
    Ahead R src m s f st0 strand row acc (done ++ more) a taken s0 where
  path := h.path
  holed := h.holed
  eaten := h.eaten
  owned := h.owned
  rooted := by rw [roots]; exact h.rooted
  placed := by rw [roots]; exact h.placed
  valid := by
    have valid := h.valid
    unfold ValidWith keepsValid at valid ⊢
    rw [roots]
    exact valid
  logged := h.logged
  exact := by rw [roots]; exact h.exact

/-- A moved part: the row finds its place and takes its value, where the acts
read it. -/
theorem does_ahead_moved (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (recording : m.record = true)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store) {n : Nat}
    (places : PlacesAt R src m prior s f strand fn rd written n) {p : Tree}
    (inside : Walked fn f.point.pos written p) (place : p.prod = "place") {name name' root : String} {q : PlaceAt}
    (gives : placeActs rd name n p = some (acts, q)) (atRoot : q.root = some root) (through : q.through = none)
    (steps : q.path ≠ []) (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ acts ++ [.read name' root q.path]))
    (plain : (st0.applyAll (done ++ acts)).formal? root = none) {k : Held → Row SourcePt}
    (ahead : Ahead R src m s f st0 strand
      (withPlace (R.params src) (R.source src) f.readAct rd.names n p fun q => .consume q.place k) acc done a taken s0)
    (rest : ∀ v b out s1 acc h,
      Along R src m prior s f st0 inputs (done ++ acts ++ [.read name' root q.path]) b out →
      Ahead R src m s f st0 strand (k (.owned v)) acc (done ++ acts ++ [.read name' root q.path]) b (h :: taken) s1 →
      (∃ p, b.place root = some p ∧ p.root = h.root) → (∀ r, b.place r = a.place r) →
      (∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ acts ++ [.read name' root q.path])) b w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ acts ++ [.read name' root q.path])))
            ((st0.applyAll (done ++ acts ++ [.read name' root q.path])).canon name') = some (.owned v) ∧
          ValueTyped (st0.applyAll (done ++ acts ++ [.read name' root q.path])) w name') →
      Does strand.reach Post (R.SiteReached src) (k (.owned v)) s1 acc) :
    Does strand.reach Post (R.SiteReached src)
      (withPlace (R.params src) (R.source src) f.readAct rd.names n p fun q => .consume q.place k) s0 acc := by
  have listed : (⟨.root root, q.path⟩ : ActPath) ∈ q.paths := by
    unfold PlaceAt.paths
    rw [atRoot, through]
    exact List.mem_cons_self
  refine does_ahead_place row recording apart places inside place gives along edge
    (fun _ => ⟨_, _, listed, rfl, edge⟩) ahead ?_
  rintro ⟨h, keys⟩ b out s1 acc along ahead same_ is
  dsimp only at ahead is ⊢
  obtain ⟨after, onEdge⟩ := edge
  have formed := row.formed _ after onEdge
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨well, v, holds, covers⟩ := acts_covered row.laws along.taken row.wellFormed formed.1 along.admits
  have one : (Act.read name' root q.path : Act (R.setting src)).formedIn (st0.applyAll (done ++ acts)) = true := by
    have formed := formed.2
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  have known : ((st0.applyAll (done ++ acts)).rootVer root).isSome = true := by
    have one := one
    simp only [Act.formedIn, Bool.and_eq_true] at one
    have capture := one.1.2
    unfold State.capturePath State.versionType at capture
    rw [Bool.and_eq_true] at capture
    cases at_ : (st0.applyAll (done ++ acts)).rootVer root with
    | none => rw [at_] at capture; simp at capture
    | some _ => rfl
  have used : q.InUse (st0.applyAll (done ++ acts)) [.read name' root q.path] := by
    refine ⟨fun _ r eq => ?_, .inr ⟨_, List.mem_cons_self, _, listed, [], ?_⟩,
      fun none_ => absurd (atRoot.symm.trans none_) (by simp)⟩
    · rw [atRoot] at eq
      cases eq
      exact known
    · rw [List.append_nil]
      rfl
  have same : h.redirectBy strand.reach.redirect = h := by
    rw [row.plain]
    rfl
  cases hd : ({ kind := .consume, place := h } : Access).defined s1 strand.reach.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · rw [← RowResult.stuck.inj eq] at owner
      exact absurd owner consume_reason
  | true =>
    cases hg : s1.get? h with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [execRow, same, hd, hg] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq] at owner
        exact absurd owner consume_reason
    | some value =>
      cases hp : s1.put h none with
      | none =>
        refine ⟨fun t' events c eq => ?_, fun why eq owner => ?_⟩ <;> simp only [execRow, same, hd, hg, hp] at eq
        · cases eq
        · rw [← RowResult.stuck.inj eq] at owner
          exact absurd owner consume_reason
      | some s2 =>
        have move : RowAdvance strand.reach (.consume h k) s1 { kind := .consume, place := h }
            [.access { kind := .consume, place := h } none] (k value) s2 := .consume (by rw [same]) hd hg hp
        have away := ahead.clear apart _ _ _ _ _ _ _ .entry move (by simp)
        have got : b.store.get? h = some value := (ahead.holed.same _ away).symm.trans hg
        have there : b.store.placeExists h = true := by
          have there := ahead.holed.defined (by simp) away hd
          simp only [Access.defined, Bool.and_eq_true] at there
          exact there.1.1
        have placedAt : ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b w →
            placeUnder (R.setting src) (st0.applyAll (done ++ acts)) w root q.path = some h :=
          fun w holds covers => (((is w holds covers there used).at_root atRoot).1 root atRoot).1
        obtain ⟨⟨u, rfl⟩, r, mem, named, at_⟩ := part_owned covers plain steps (placedAt v holds covers) got
        have taken_ := taken_one (σ := R.setting src) (st := st0.applyAll (done ++ acts))
          (act := .read name' root q.path) (a := b) (b := b) (prior := out) fun w holds covers =>
            ⟨[], fun _ _ => rfl, (read_taken row.laws well one covers plain (placedAt w holds covers) got).1⟩
        have ahead' := ahead.take recording apart (by rw [same]; exact hd) (by rw [same]; exact hg)
          (by rw [same]; exact hp) (by rw [same]; exact part_inner plain steps (placedAt v holds covers))
          (by rw [same]; exact ⟨r, mem, at_⟩)
        have still := ahead'.still (more := [.read name' root q.path]) (by
          rw [State.applyAll_append]
          exact (Extend.perform_quiet row.laws (Extend.wellFormed_iff.1 well) _ one rfl).1.roots)
        have goes := rest u b _ s2 _ _ (along.step taken_ fun _ => rfl) still (by rw [same, ← named]; exact at_) same_ fun w from_ _ => by
          rw [State.applyAll_append]
          exact read_value row.laws well one plain placedAt got from_
        rw [same] at goes
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg, hp] at eq
        · exact goes.1 t' events c eq
        · exact goes.2 why eq

end Moving

end FormsProof

end Kernel
