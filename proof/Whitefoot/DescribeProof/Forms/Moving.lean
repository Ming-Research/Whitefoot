import Whitefoot.DescribeProof.Forms.Eaten

/-!
# The operands of a row that moved a part (part L8, #2122)

A row that moves a part of an owner leaves the owner without it at once, while
its acts read the part and end the owner after the last operand. In between
the row and its acts stand at two stores (`Ahead`). An operand evaluated there
takes its acts as one at one store does: `does_ahead_atom` and
`does_ahead_place` are `does_expr` and `does_place` for such a row.
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof DescribeProof.Formed

section Trace

variable {P : Type} {m : Machine P} {s : StrandId}

theorem rowTrace_append (recording : m.record = true) (acc es : List RowEvent) :
    rowTrace m s (acc ++ es) = Creation.appendEvents (rowTrace m s acc) s (m.originOf s) (es.map RowEvent.toEvKind) := by
  unfold rowTrace Machine.emit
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

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done acts : List (Act (R.setting src))} {a b : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
  {written : Tree → Tree} {taken : List Place} {acc : List RowEvent} {s0 : Store}
  {Post : Store → List RowEvent → Control SourcePt → Prop}

/-- An operand evaluated from both stores leaves the row ahead of its acts by
the same places. -/
theorem Ahead.walk (row : AtPoint R src m s f st0 strand fn pt pi rd fuel) (recording : m.record = true)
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
    obtain ⟨x, v, inside, kind, eq⟩ := h.eaten q mem
    exact ⟨x, v, List.mem_append_left _ inside, kind, eq⟩
  owned := fun q mem => by
    rw [eats.kept q mem]
    exact h.owned q mem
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
    obtain ⟨after, listed⟩ := edge
    have formed := row.formed _ after listed
    rw [actsFormed_append, Bool.and_eq_true] at formed
    have admits := acts_covered row.laws along.taken row.wellFormed formed.1 along.admits
    have comes := acts_comes row.laws more admits.1 formed.2 admits.2 eating
    intro r mem q at_ held got refers valid
    rw [State.applyAll_append] at mem
    obtain ⟨⟨r', mem', eq⟩, at', got', valid', spared⟩ := comes r mem q at_ held got refers valid
    rcases h.exact r' mem' q (by rw [eq]; exact at') held got' refers valid' with old | ended
    · refine .inl ?_
      cases targets : held.targets with
      | none => simp [targets] at refers
      | some ts =>
        obtain ⟨i, _, last, _⟩ := h.logged _ _ _ (h.reference got' refers) targets
        refine (valid_over recording events acc old (held := held) (i := i) (by rw [targets]; exact last)
          fun e mem => ?_).1
        obtain ⟨c, v, eq, read | ⟨consume, had, gone⟩⟩ := eats.records e mem
        · exact ⟨c, v, eq, .inl read⟩
        · exact ⟨c, v, eq, .inr ⟨consume, spared _ had gone⟩⟩
    · exact .inr ended

/-- An atom of the statement, evaluated by a row that is ahead of its acts. -/
theorem does_ahead_atom (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel written)
    (recording : m.record = true)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store) {ak : List Tree}
    (inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn) {name x : String}
    (gives : atomActs rd name fuel (.node "atom" ak) = some (acts, x))
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ acts))
    {k : Held → Row SourcePt}
    (ahead : Ahead R src m s f st0 strand
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) k) acc done a taken s0)
    (rest : ∀ h b out s1 acc, Along R src m prior s f st0 inputs (done ++ acts) b out →
      Ahead R src m s f st0 strand (k h) acc (done ++ acts) b taken s1 →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        contentIn (evalAll (R.setting src) v (st0.applyAll (done ++ acts))) ((st0.applyAll (done ++ acts)).canon x) =
          some h) →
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
  obtain ⟨value, stop⟩ := walked along edge (fun ne => absurd rfl ne)
    ((row.expressions.values s f strand row.ready row.at_ fn row.fn_ pi.stmt rd fuel f.point.pos written row.reads
      _ inside name acts x gives' _ a held acc (along.inRow ahead.valid edge)).2
        ⟨k, s0, by rw [same]; exact ahead.path, ahead.holed.complete⟩ fin (by rw [same]; exact walk))
  rcases beside_atom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) ahead.holed
      (ahead.clear apart) walk acc with ⟨why, run, owner⟩ | ⟨s1, t', events, h, eq, to, run, holed, eats⟩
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
      (ahead.walk row.toAtPoint recording along edge (atom_eats gives) more left.1 to holed eats) says
    unfold Does
    rw [run]
    exact goes

/-- A place of the statement, found by a row that is ahead of its acts. -/
theorem does_ahead_place (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel written)
    (recording : m.record = true)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store) {p : Tree}
    (inside : Walked fn f.point.pos written p) (place : p.prod = "place") {name : String} {q : PlaceAt}
    (gives : placeActs rd name fuel p = some (acts, q)) (along : Along R src m prior s f st0 inputs done a held)
    {later : List (Act (R.setting src))} (edge : OnEdge R src f st0 (done ++ acts ++ later))
    (uses : q.paths ≠ [] → ∃ act path, path ∈ q.paths ∧ act.place? = some path ∧
      OnEdge R src f st0 (done ++ acts ++ [act]))
    {k : Place → Row SourcePt}
    (ahead : Ahead R src m s f st0 strand
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc done a taken s0)
    (rest : ∀ h b out s1 acc, Along R src m prior s f st0 inputs (done ++ acts) b out →
      Ahead R src m s f st0 strand (k h) acc (done ++ acts) b taken s1 →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        b.store.placeExists h = true → q.InUse (st0.applyAll (done ++ acts)) later →
          q.Is (st0.applyAll (done ++ acts)) b v h) →
      Does strand.reach Post (R.SiteReached src) (k h) s1 acc) :
    Does strand.reach Post (R.SiteReached src)
      (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) s0 acc := by
  obtain ⟨fin, walk, _⟩ := ends_place (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    f.readAct rd.names fuel p a.store
  obtain ⟨value, stop⟩ := walked along edge.before uses
    (row.expressions.places s f strand row.ready row.at_ fn row.fn_ pi.stmt rd fuel f.point.pos written row.reads p
      place inside name acts q gives later _ a held acc
      (along.inRow (acts := acts ++ later) ahead.valid (by rw [← List.append_assoc]; exact edge))
      ⟨k, s0, ahead.path, ahead.holed.complete⟩ fin walk)
  rcases beside_place (R.params src) (R.source src) f.readAct rd.names fuel p ahead.holed (ahead.clear apart) walk acc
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
      (ahead.walk row.toAtPoint recording along edge.before ((walks_eat rd fuel).place name p _ gives) more left.1 to
        holed eats) says
    unfold Does
    rw [run]
    exact goes

end Moving

end FormsProof

end Kernel
