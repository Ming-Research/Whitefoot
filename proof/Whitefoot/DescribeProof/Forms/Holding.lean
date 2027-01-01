module

public import Whitefoot.DescribeProof.Forms.Binding
public import Whitefoot.DescribeProof.Forms.EndedOwners
public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.RowActsStatements.ArgumentBorrows
public import Whitefoot.RowReasons.Operands
public import Whitefoot.StateProof.DomainAtom

/-!
# The first row of a statement that moves a part (part L8, #2122)

The row evaluates the held operands in order, each into a binding of its own,
and ends the owners the parts were moved out of (`holdRow`). Its acts are those
of `partMoveActs`, which end the owners last. `hold_takes` says the row goes on
by the edge with these acts.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof DescribeProof.Formed

section Acts

variable {σ : StateSetting}

theorem takeWhile_all {α : Type} {p : α → Bool} : ∀ l : List α, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | x :: l, each => by
    rw [List.takeWhile_cons, each x List.mem_cons_self]
    simp only [↓reduceIte]
    rw [takeWhile_all l fun y mem => each y (List.mem_cons_of_mem _ mem)]

theorem stepsActs_some {rd : ActReads σ} {name : String} {fuel j : Nat} {s : Tree} {rest : List Tree}
    {acts : List (Act σ)} {path : SPath} (gives : stepsActs rd name fuel j (s :: rest) = some (acts, path)) :
    path ≠ [] := by
  cases fuel with
  | zero => simp [stepsActs] at gives
  | succ n =>
    unfold stepsActs at gives
    repeat' split at gives
    all_goals first
      | (cases gives; done)
      | (cases gives; exact List.cons_ne_nil _ _)
      | (obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 gives; cases eq; exact List.cons_ne_nil _ _)

/-- A place below a binding that is no reference, and which goes through no run,
is a proper part of the binding's root. -/
theorem placeActs_rooted {rd : ActReads σ} {name : String} {fuel : Nat} {x : Tok} {steps : List Tree}
    {acts : List (Act σ)} {q : PlaceAt} (some_ : steps.isEmpty = false) (owned : steps.any isReferentStep = false)
    (bare : ∀ s ∈ steps, hasNode s.kids "range_tail" = false)
    (gives : placeActs rd name fuel (.node "place" (.node "pbase" [.leaf x] :: steps)) = some (acts, q)) :
    ∃ root, rd.base x.text = some root ∧ q.root = some root ∧ q.through = none ∧ q.path ≠ [] := by
  cases fuel with
  | zero => simp [placeActs] at gives
  | succ n =>
    cases steps with
    | nil => cases some_
    | cons s rest =>
      have all : (s :: rest).takeWhile (fun s => !hasNode s.kids "range_tail") = s :: rest :=
        takeWhile_all _ fun s mem => by rw [bare s mem]; rfl
      have none_ : isReferentStep s = false := by
        rw [List.any_cons, Bool.or_eq_false_iff] at owned
        exact owned.1
      have kids : (Tree.node "place" (.node "pbase" [.leaf x] :: s :: rest)).kids =
          .node "pbase" [.leaf x] :: s :: rest := rfl
      unfold placeActs at gives
      simp only [kids] at gives
      obtain ⟨root, look, gives⟩ := Option.bind_eq_some_iff.1 gives
      simp only [all, List.drop_length, none_, Bool.false_eq_true, ↓reduceIte] at gives
      obtain ⟨⟨as, path⟩, below, eq⟩ := Option.map_eq_some_iff.1 gives
      cases eq
      exact ⟨root, look, rfl, rfl, stepsActs_some below⟩

/-- The acts of an atom that is a place and no measure. -/
theorem atomActs_place {rd : ActReads σ} {name v : String} {fuel : Nat} {ap : String} {ks : List Tree}
    {acts : List (Act σ)} (measure : rd.measure (.node "place" ks) = none)
    (gives : atomActs rd name fuel (.node ap [.node "place" ks]) = some (acts, v)) :
    ∃ n as q act, fuel = n + 1 ∧ placeActs rd name n (.node "place" ks) = some (as, q) ∧ q.reading name = some act ∧
      acts = as ++ [act] ∧ v = name := by
  cases fuel with
  | zero => simp [atomActs] at gives
  | succ n =>
    have eq : atomActs rd name (n + 1) (.node ap [.node "place" ks]) =
        (do
          let (as, q) ← placeActs rd name n (.node "place" ks)
          return (as ++ [← q.reading name], name)) := by
      have kids : (Tree.node ap [.node "place" ks]).kids = [.node "place" ks] := rfl
      unfold atomActs
      rw [kids]
      split
      all_goals first
        | (exfalso; simp_all; done)
        | skip
      simp only [List.cons.injEq, and_true] at *
      subst_vars
      rw [measure]
    rw [eq] at gives
    obtain ⟨⟨as, q⟩, place, gives⟩ := Option.bind_eq_some_iff.1 gives
    obtain ⟨act, reading, gives⟩ := Option.bind_eq_some_iff.1 gives
    cases gives
    exact ⟨n, as, q, act, rfl, place, reading, rfl, rfl⟩

/-- The acts that hold the operand `e.2` in the binding `e.1`. -/
def heldActs (rd : ActReads σ) (fuel : Nat) (pos : SPos) (nm : String → String) :
    String × Tree → Option (List (Act σ)) := fun (x, a) => do
  let taken := if (movedPart? a).isSome then Tree.node a.prod (a.kids.drop 1) else a
  guard !((movedPart? a).isSome && ((taken.kids.any fun p => (rd.measure p).isSome) ||
    ((movedPart? a).bind fun y => rd.names.lookup y).isNone))
  let (acts, v) ← atomActs rd (nm x) fuel taken
  return acts ++ [Act.declare x (binderName x pos) v (nm s!"{x} version")]

theorem partMoveActs_some {rd : ActReads σ} {fuel : Nat} {pos : SPos} {move : PartMove} {nm : String → String}
    {acts : List (Act σ)} (gives : partMoveActs rd fuel pos move nm = some acts) :
    ∃ holds, move.held.mapM (heldActs rd fuel pos nm) = some holds ∧
      acts = holds.flatten ++ move.ended.map fun r => .write r [] .consumed (nm s!"{r} ended") := by
  unfold partMoveActs at gives
  obtain ⟨holds, held, gives⟩ := Option.bind_eq_some_iff.1 gives
  cases gives
  exact ⟨holds, held, rfl⟩

theorem guard_some {b : Bool} {u : Unit} (holds : (guard (b = true) : Option Unit) = some u) : b = true := by
  cases b with
  | false => simp [guard] at holds
  | true => rfl

theorem heldActs_some {rd : ActReads σ} {fuel : Nat} {pos : SPos} {nm : String → String} {x : String} {a : Tree}
    {acts : List (Act σ)} (gives : heldActs rd fuel pos nm (x, a) = some acts) :
    ∃ as v, atomActs rd (nm x) fuel (if (movedPart? a).isSome then Tree.node a.prod (a.kids.drop 1) else a) =
        some (as, v) ∧ acts = as ++ [.declare x (binderName x pos) v (nm s!"{x} version")] ∧
      ((movedPart? a).isSome = true → ∀ p ∈ a.kids.drop 1, rd.measure p = none) ∧
      ∀ y, movedPart? a = some y → ∃ c, rd.names.lookup y = some c := by
  unfold heldActs at gives
  dsimp only at gives
  obtain ⟨_, plain, gives⟩ := Option.bind_eq_some_iff.1 gives
  obtain ⟨⟨as, v⟩, atom, gives⟩ := Option.bind_eq_some_iff.1 gives
  cases gives
  have holds := guard_some plain
  refine ⟨as, v, atom, rfl, fun part p mem => ?_, fun y part => ?_⟩
  · have none_ : (!(true && (((a.kids.drop 1).any fun p => (rd.measure p).isSome) ||
        ((movedPart? a).bind fun y => rd.names.lookup y).isNone))) = true := by
      rw [part] at holds
      exact holds
    rw [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff] at none_
    exact Option.not_isSome_iff_eq_none.1 (List.any_eq_false.1 none_.1 p mem)
  · rw [part] at holds
    have named : (rd.names.lookup y).isNone = false := by
      rw [Option.isSome_some, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff] at holds
      exact holds.2
    cases look : rd.names.lookup y with
    | some c => exact ⟨c, rfl⟩
    | none =>
      rw [look] at named
      cases named

theorem holding_crosses {act : Act σ} (h : holding act = true) : crosses act = false := by
  cases act <;> first | rfl | cases h

theorem held_holding {rd : ActReads σ} {fuel : Nat} {pos : SPos} {nm : String → String} :
    ∀ (ops : List (String × Tree)) {holds : List (List (Act σ))}, ops.mapM (heldActs rd fuel pos nm) = some holds →
      ∀ act ∈ holds.flatten, holding act = true
  | [], holds, gives => by
    have none_ : holds = [] := by simpa using gives.symm
    subst none_
    exact fun _ mem => nomatch mem
  | (x, a) :: ops, holds, gives => by
    obtain ⟨one, more, rfl, first, others⟩ := DomainAtom.mapM_cons_some gives
    obtain ⟨as, v, atom, rfl, _⟩ := heldActs_some first
    intro act mem
    rw [List.flatten_cons] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · have eaten := atom_eats atom act mem
        cases act <;> first | rfl | exact eaten
      · rw [List.mem_singleton.1 mem] <;> rfl
    · exact held_holding ops others act mem

/-- The acts of a part move's first row stay in the row. -/
theorem partMoveActs_within {rd : ActReads σ} {fuel : Nat} {pos : SPos} {move : PartMove} {nm : String → String}
    {acts : List (Act σ)} (gives : partMoveActs rd fuel pos move nm = some acts) : Within acts := by
  obtain ⟨holds, held, rfl⟩ := partMoveActs_some gives
  intro act mem
  rcases List.mem_append.1 mem with mem | mem
  · exact holding_crosses (held_holding _ held act mem)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl

end Acts

section Releases

variable {P : Type}

theorem prefix_runs {r : StrandReach} {start row : Row P} {initial s : Store} {acc : List RowEvent}
    (path : RowPrefix r start initial row s acc) : execRow r start initial [] = execRow r row s acc := by
  induction path with
  | entry => rfl
  | step _ move ih => exact ih.trans (move.runs _)

/-- What a strand owes of the owners a row ended. -/
theorem owed_ended {r : StrandReach} (plain : r.redirect = []) {act : ActId} {ended : List String}
    {left : List (Place × (Owned → List ObjId))} (same : left.map (·.1) = ended.map (Place.binding act)) :
    owedConsumes r [] left = ended.map (consumeOf act) := by
  unfold owedConsumes
  rw [List.filter_eq_self.2 fun x _ => by simp]
  have over : (left.map fun x => RowEvent.access { kind := .consume, place := x.1.redirectBy r.redirect } none) =
      (left.map (·.1)).map fun p => .access { kind := .consume, place := p.redirectBy r.redirect } none := by
    rw [List.map_map]
    rfl
  rw [over, same, List.map_map, plain]
  rfl

theorem emptied_ended {act : ActId} : ∀ (ended : List String) (s : Store),
    s.emptied ((RowEvent.accesses (ended.map (consumeOf act))).map (·.place)) =
      ended.foldl (fun t c => t.setRoot (.binding act c) none) s
  | [], _ => rfl
  | c :: rest, s => emptied_ended rest (s.setRoot (.binding act c) none)

end Releases

section Holding

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done acts : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
  {written : Tree → Tree} {taken : List Place} {acc : List RowEvent} {s0 : Store}
  {Post : Store → List RowEvent → Control SourcePt → Prop}

/-- What the reading gives of an operand the first row holds: an atom it gives
a type, or the move of a proper part of one of the owners `ended`, selected by
no step through a reference or a run. -/
inductive HeldAtom (fn : SourceFn) (pos : SPos) (rd : ActReads (R.setting src)) (written : Tree → Tree)
    (ended : List String) : Tree → Prop
  | value (ak : List Tree) : movedPart? (.node "atom" ak) = none →
      (pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn →
      (rd.exprTy (atomExpr (.node "atom" ak))).isSome = true → HeldAtom fn pos rd written ended (.node "atom" ak)
  | part (ap : String) (w x : Tok) (steps : List Tree) (root : String) : steps.isEmpty = false →
      steps.any isReferentStep = false → (∀ s ∈ steps, hasNode s.kids "range_tail" = false) →
      rd.names.lookup x.text = some root → root ∈ ended →
      Walked fn pos written (.node "place" (.node "pbase" [.leaf x] :: steps)) →
      HeldAtom fn pos rd written ended (.node ap [.leaf w, .node "place" (.node "pbase" [.leaf x] :: steps)])

theorem AtReads.formal? (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (edge : OnEdge R src f st0 (done ++ acts)) (each : ∀ act ∈ acts, holding act = true) {r : String}
    (plain : (st0.applyAll done).formal? r = none) : (st0.applyAll (done ++ acts)).formal? r = none := by
  obtain ⟨after, listed⟩ := edge
  have formed := row.formed _ after listed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  rw [State.applyAll_append]
  exact acts_formal? row.laws (acts_wellFormed row.laws row.wellFormed formed.1) formed.2 each plain

theorem holding_eats {acts : List (Act (R.setting src))} (eating : Eating acts) :
    ∀ act ∈ acts, holding act = true := by
  intro act mem
  have eaten := eating act mem
  cases act <;> first | rfl | exact eaten

/-- Where the row writes a direct borrow it holds, the place borrowed exists,
or the row from there meets any conclusion. No access of the row reads that
place, so no lemma on the row's reads gives it. -/
def HeldBorrows (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (strand : Strand SourcePt) (names : List (String × String)) (fuel : Nat) (pos : SPos)
    (held : List (String × Tree)) (next : Row SourcePt) : Prop :=
  ∀ before x a rest p keys u acc, held = before ++ (x, a) :: rest → borrowedOutright (atomExpr a) ≠ none →
    RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.write (Place.binding f.readAct (binderName x pos)) (.ref p keys)
        (holdAll (R.params src) (R.source src) f.readAct names fuel pos rest next)) u acc →
    u.borrowedThere p = true ∨ ∀ Post Site, Does strand.reach Post Site
      (.write (Place.binding f.readAct (binderName x pos)) (.ref p keys)
        (holdAll (R.params src) (R.source src) f.readAct names fuel pos rest next)) u acc

/-- A row that holds operands ends by its continuation or outside the source. -/
theorem holdAll_ends {P : Type} {K : Control P → Prop} {prm : RowParams} {source : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {pos : SPos} {next : Row P} (ends : RowEnds K RowFine next) :
    ∀ held : List (String × Tree), RowEnds K RowFine (holdAll prm source act scope fuel pos held next)
  | [] => ends
  | (_, _) :: rest => RowReasons.ends_withAtom fun v => .write _ v _ (holdAll_ends ends rest)

/-- Where the row completes, the record of the binding gives the place. Where
an operation stops it, `ArgumentBorrowsPresent` does. Any other stop owes
nothing. -/
theorem held_operand_borrows {w : Witness R} {permits : HostPermits} (borrows : ArgumentBorrowsPresent)
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (described : R.Described src env entryStart (m :: prior))
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {names : List (String × String)} {ops : List (String × Tree)} {next : Row SourcePt}
    (source : ∃ fn pi stmt move, (R.source src).fn? f.point.fn = some fn ∧ posInfo fn f.point.pos = some pi ∧
      HeldStatement (R.params src) (R.source src) f.point pi stmt ∧ partMove? names stmt = some move ∧
      pi.scope = names ∧ pi.fuel = fuel ∧ move.held = ops)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (holdAll (R.params src) (R.source src) f.readAct names fuel f.point.pos ops next) m.store [])
    (ends : RowEnds (fun ctl => ∀ (Ty : Type) (n : Node Ty), ctl.waitingBinder n = []) RowFine next) :
    HeldBorrows R src m f strand names fuel f.point.pos ops next := by
  intro before x a rest p keys u acc split direct cut
  have same := (CutRow.path_runs path).symm.trans (CutRow.path_runs cut)
  cases ran : execRow strand.reach (.write (Place.binding f.readAct (binderName x f.point.pos)) (.ref p keys)
      (holdAll (R.params src) (R.source src) f.readAct names fuel f.point.pos rest next)) u acc with
  | ok store events ctl =>
    have ordinary := (holdAll_ends ends ops).exec (same.trans ran)
    exact .inl (bound_in_completed (h.runsAt free (newest_reached so.execution)) (h.tries free) ready found plain cut ran
      fun {Ty} n => ordinary Ty n).present
  | stuck why =>
    by_cases owner : stuckOwner why = some .operations
    · exact .inl ((borrows R w permits src env entryStart received h free m prior so described).2
        s f strand names fuel ops next ⟨ready, found, source, path, why, same.trans ran, owner⟩
        before x a rest p keys u acc split direct cut)
    · refine .inr fun Post Site => ⟨fun _ _ _ eq => ?_, fun why' eq own => ?_⟩
      · rw [ran] at eq
        cases eq
      · rw [ran] at eq
        cases eq
        exact absurd own owner

/-- The operands a row holds, each evaluated and bound. The parts it took are
of the owners `ended`, one at least of each owner a held operand is a part of. -/
theorem does_holds (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (origins : ∀ e, (f.point.pos, written e) ∈ typedExprs fn ∨ Walked fn f.point.pos written e →
      RowOrigin R src f fn rd f.point.pos written e) (recording : m.record = true)
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store)
    {pos : SPos} {nm : String → String} {ended : List String} {next : Row SourcePt}
    (own : ∀ c ∈ ended, referentBinding c = none) {whole : List (String × Tree)}
    (borrows : HeldBorrows R src m f strand rd.names fuel pos whole next)
    (later : List (Act (R.setting src))) (before : List (String × Tree)) (ops : List (String × Tree))
    (split : whole = before ++ ops)
    {holds : List (List (Act (R.setting src)))} {held : SValuation → Prop} {done : List (Act (R.setting src))}
    {a : ArrivalAt (R.setting src)} {taken : List Place} {acc : List RowEvent} {s0 : Store}
    (gives : ops.mapM (heldActs rd fuel pos nm) = some holds)
    (atoms : ∀ e ∈ ops, HeldAtom fn f.point.pos rd written ended e.2)
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ holds.flatten ++ later))
    (plain : ∀ c ∈ ended, (st0.applyAll done).formal? c = none)
    (stands : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (ahead : Ahead R src m s f st0 strand
      (holdAll (R.params src) (R.source src) f.readAct rd.names fuel pos ops next) acc done a taken s0)
    (rest : ∀ b out s1 acc taken', Along R src m prior s f st0 inputs (done ++ holds.flatten) b out →
      (∀ c ∈ ended, (st0.applyAll (done ++ holds.flatten)).formal? c = none) →
      (∀ r, b.place r = (R.reading src m prior s f).place r) →
      Ahead R src m s f st0 strand next acc (done ++ holds.flatten) b taken' s1 → (∀ q ∈ taken, q ∈ taken') →
      (∀ q ∈ taken', q ∈ taken ∨ ∃ c ∈ ended, q.root = .binding f.readAct c) →
      (∀ e ∈ ops, ∀ x, movedPart? e.2 = some x → ∀ c, rd.names.lookup x = some c →
        ∃ q ∈ taken', q.root = .binding f.readAct c) →
      Does strand.reach Post (R.SiteReached src) next s1 acc) :
    Does strand.reach Post (R.SiteReached src)
      (holdAll (R.params src) (R.source src) f.readAct rd.names fuel pos ops next) s0 acc := by
  induction ops generalizing before holds held done a taken acc s0 with
  | nil =>
    have none_ : holds = [] := by simpa using gives.symm
    subst none_
    simp only [List.flatten_nil, List.append_nil] at rest
    exact rest a held s0 acc taken along plain stands ahead (fun _ mem => mem) (fun _ mem => .inl mem)
      fun _ mem => nomatch mem
  | cons e ops ih =>
    obtain ⟨x, tree⟩ := e
    obtain ⟨one, more, rfl, first, others⟩ := DomainAtom.mapM_cons_some gives
    obtain ⟨as, v, atom, rfl, measured, _⟩ := heldActs_some first
    have whole : done ++ as ++ [.declare x (binderName x pos) v (nm s!"{x} version")] ++ more.flatten =
        done ++ ((as ++ [.declare x (binderName x pos) v (nm s!"{x} version")]) :: more).flatten := by simp
    rw [← whole] at edge rest
    have bound := edge.before.before
    -- The binding that holds the operand, and the operands after it.
    have after : ∀ {b : ArrivalAt (R.setting src)} {out : SValuation → Prop} {s1 : Store} {acc : List RowEvent}
        {taken1 : List Place} {h : Held}, Along R src m prior s f st0 inputs (done ++ as) b out →
        Ahead R src m s f st0 strand (.write (Place.binding f.readAct (binderName x pos)) h
          (holdAll (R.params src) (R.source src) f.readAct rd.names fuel pos ops next)) acc (done ++ as) b taken1 s1 →
        (∀ r, b.place r = a.place r) →
        (∀ v', out v' → CoversUnder (R.setting src) (st0.applyAll (done ++ as)) b v' →
          contentIn (evalAll (R.setting src) v' (st0.applyAll (done ++ as))) ((st0.applyAll (done ++ as)).canon v) =
            some h ∧ ValueTyped (st0.applyAll (done ++ as)) v' v) →
        (∀ c ∈ ended, (st0.applyAll (done ++ as)).formal? c = none) → (∀ q ∈ taken, q ∈ taken1) →
        (∀ q ∈ taken1, q ∈ taken ∨ ∃ c ∈ ended, q.root = .binding f.readAct c) →
        (∀ y, movedPart? tree = some y → ∀ c, rd.names.lookup y = some c →
          ∃ q ∈ taken1, q.root = .binding f.readAct c) →
        Does strand.reach Post (R.SiteReached src) (.write (Place.binding f.readAct (binderName x pos)) h
          (holdAll (R.params src) (R.source src) f.readAct rd.names fuel pos ops next)) s1 acc := by
      intro b out s1 acc taken1 h along1 ahead1 same1 value1 plain1 sub1 from1 moved1
      refine does_ahead_declare row recording along1 bound (fun w holds covers =>
        ⟨⟨binder_own _ _, (same1 _).trans ((stands _).trans (reading_place (binder_own _ _))),
          (value1 w holds covers).1.symm, rfl⟩, (value1 w holds covers).2⟩) ahead1
        fun b2 out2 s2 acc2 along2 ahead2 same2 => ?_
      refine ih (before ++ [(x, tree)]) (by simp [split]) others
        (fun e mem => atoms e (List.mem_cons_of_mem _ mem)) along2 edge
        (fun c mem => row.formal? bound (fun act mem => by rw [List.mem_singleton.1 mem]; rfl) (plain1 c mem))
        (fun r => by rw [same2, same1, stands]) ahead2 fun b3 out3 s3 acc3 taken3 along3 plain3 stands3 ahead3 sub3 from3
          moved3 => ?_
      refine rest b3 out3 s3 acc3 taken3 along3 plain3 stands3 ahead3 (fun q mem => sub3 q (sub1 q mem))
        (fun q mem => (from3 q mem).elim (from1 q) .inr) fun e mem y part c look => ?_
      rcases List.mem_cons.1 mem with rfl | mem
      · obtain ⟨q, inside, root⟩ := moved1 y part c look
        exact ⟨q, sub3 q inside, root⟩
      · exact moved3 e mem y part c look
    have here := atoms _ List.mem_cons_self
    dsimp only at here
    unfold holdAll at ahead ⊢
    cases here with
    | value ak whole_ inside given =>
      rw [whole_] at atom
      have atom : atomActs rd (nm x) fuel (.node "atom" ak) = some (as, v) := atom
      refine does_ahead_atom row recording apart inside (origins _ (.inl inside)) atom along bound.before ahead
        (fun direct p keys u acc path =>
          (borrows before x _ ops p keys u acc split direct path).imp_right fun done => done _ _)
        fun h b out s1 acc along1 ahead1 same1 value1 => ?_
      exact after along1 ahead1 same1 (fun w holds covers => (value1 w holds covers).imp_right fun typed => typed given)
        (fun c mem => row.formal? bound.before (holding_eats (atom_eats atom)) (plain c mem))
        (fun _ mem => mem) (fun _ mem => .inl mem) fun y part => by rw [whole_] at part; cases part
    | part ap w y steps root some_ owned bare look inside_ walked =>
      have part : movedPart? (.node ap [.leaf w, .node "place" (.node "pbase" [.leaf y] :: steps)]) = some y.text := by
        simp [movedPart?, Tree.kids, some_, owned]
      rw [part] at atom
      have atom : atomActs rd (nm x) fuel (.node ap [.node "place" (.node "pbase" [.leaf y] :: steps)]) = some (as, v) :=
        atom
      have measure := measured (by rw [part]; rfl) (.node "place" (.node "pbase" [.leaf y] :: steps))
        (by simp [Tree.kids])
      obtain ⟨n, before, q, act, rfl, place, reading, rfl, rfl⟩ := atomActs_place measure atom
      obtain ⟨root', look', atRoot, through, steps_⟩ := placeActs_rooted some_ owned bare place
      rw [ActReads.base_bound look] at look'
      cases look'
      have eq : act = .read (nm x) root q.path := by
        unfold PlaceAt.reading at reading
        rw [through, atRoot] at reading
        exact (Option.some.inj reading).symm
      subst eq
      have parts : done ++ (before ++ [Act.read (nm x) root q.path]) = done ++ before ++ [.read (nm x) root q.path] :=
        (List.append_assoc _ _ _).symm
      have reads := bound.before
      rw [parts] at reads
      have walk : ∀ k : Held → Row SourcePt, withAtom (R.params src) (R.source src) f.readAct rd.names (n + 1)
          (.node ap [.leaf w, .node "place" (.node "pbase" [.leaf y] :: steps)]) k =
            withPlace (R.params src) (R.source src) f.readAct rd.names n
              (.node "place" (.node "pbase" [.leaf y] :: steps)) fun q => .consume q.place k := by
        intro k
        simp only [withAtom, Tree.kids]
      rw [walk] at ahead ⊢
      have places := row.placesAt (fun p hp => origins p (.inr hp)) (Nat.le_succ n)
      refine does_ahead_moved row recording apart places walked rfl place atRoot through steps_
        along reads
        (row.formal? reads.before (holding_eats ((walks_eat rd n).place _ _ _ place)) (plain root inside_))
        ahead fun u b out s1 acc h along1 ahead1 at1 same1 value1 => ?_
      have under : h.root = .binding f.readAct root := by
        obtain ⟨p, at_, eq⟩ := at1
        rw [same1, stands, reading_place (own root inside_)] at at_
        cases at_
        exact eq.symm
      rw [← parts] at along1 ahead1 value1
      refine after along1 ahead1 same1 value1
        (fun c mem => row.formal? bound.before (holding_eats (atom_eats atom)) (plain c mem))
        (fun _ mem => List.mem_cons_of_mem _ mem)
        (fun q mem => (List.mem_cons.1 mem).elim (fun eq => .inr ⟨root, inside_, by rw [eq]; exact under⟩) .inl)
        fun z moved c look' => ?_
      rw [part] at moved
      cases moved
      rw [look] at look'
      cases look'
      exact ⟨h, List.mem_cons_self, under⟩

/-- The first row of a statement that moves a part goes on by the edge whose
acts hold the operands and end the owners. -/
theorem hold_takes (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (origins : ∀ e, (f.point.pos, written e) ∈ typedExprs fn ∨ Walked fn f.point.pos written e →
      RowOrigin R src f fn rd f.point.pos written e)
    (scope : pi.scope = rd.names) (fuels : pi.fuel = fuel) (recording : m.record = true)
    (reads : ReadsTrace (R.setting src) (R.history src))
    (apart : OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store)
    {move : PartMove} {second : Nat}
    {left : List (Place × (Owned → List ObjId))} {nm : String → String}
    (remains : (R.params src).remaining pt f.readAct move.ended = some left)
    (left_ : left.map (·.1) = move.ended.map (Place.binding f.readAct))
    (borrows : HeldBorrows R src m f strand rd.names fuel pt.pos move.held
      (.finish (.scopeExit [] left ({ pt with phase := second } : SourcePt))))
    (gives : partMoveActs rd fuel pt.pos move nm = some acts) (some_ : move.ended ≠ []) (distinct : move.ended.Nodup)
    (atoms : ∀ e ∈ move.held, HeldAtom fn f.point.pos rd written move.ended e.2)
    (covered : ∀ c ∈ move.ended, ∃ e ∈ move.held, ∃ x, movedPart? e.2 = some x ∧ rd.names.lookup x = some c)
    (own : ∀ c ∈ move.ended, referentBinding c = none) (plain : ∀ c ∈ move.ended, st0.formal? c = none)
    (edge : OnEdge R src f st0 acts) (along : Along R src m prior s f st0 inputs [] a held)
    (ahead : Ahead R src m s f st0 strand
      (holdRow (fun q _ => q) (R.params src) (R.source src) pt f.readAct pi move second) acc [] a [] s0)
    {es : List (SymEdge (R.setting src))} {e : SymEdge (R.setting src)} (mem : e ∈ es) (acts_ : e.acts = acts)
    (dst : e.dst = { pt with phase := second }) (call : e.call = none) (exit : e.exit = none) (opens : e.opens = []) :
    Does strand.reach (Went R src m prior s f st0 inputs strand.reach es) (R.SiteReached src)
      (holdRow (fun q _ => q) (R.params src) (R.source src) pt f.readAct pi move second) s0 acc := by
  have within := partMoveActs_within gives
  obtain ⟨holds, held_, rfl⟩ := partMoveActs_some gives
  unfold holdRow at ahead ⊢
  rw [remains] at ahead ⊢
  dsimp only at ahead ⊢
  rw [scope, fuels] at ahead ⊢
  have stands : ∀ r, a.place r = (R.reading src m prior s f).place r := fun r => by rw [along.begins]
  refine does_holds row origins recording apart own borrows _ [] move.held rfl held_ atoms along edge plain stands ahead
    fun b out s1 acc taken along1 plain1 stands1 ahead1 _ from1 moved1 => does_finish ?_
  rw [List.nil_append] at along1 plain1 ahead1
  have ran := prefix_runs ahead1.path
  have owed := owed_ended row.plain left_
  obtain ⟨b', out', along2, valid, holed, placed⟩ := ahead1.toLagging.releases row recording reads
    (fun r => nm s!"{r} ended") move.ended some_ distinct along1 edge plain1 own
    (fun c mem => by rw [stands1, reading_place (own c mem)])
    (fun c mem => by
      obtain ⟨e, inside, x, part, look⟩ := covered c mem
      exact moved1 e inside x part c look)
    (fun q mem => (from1 q mem).elim (fun no => nomatch no) id)
    (fun before c after eq => ⟨s1, acc, [], left, _, before.map (consumeOf f.readAct), after.map (consumeOf f.readAct), ran, by
      rw [owed, eq, List.map_append, List.map_cons], rfl⟩)
    ⟨acc, _, ran⟩
    fun x held at_ refers => ahead1.holed.complete.references _ held at_ refers
  have owes : leftOwed strand.reach (st0.applyAll e.acts) f.readAct
      (.scopeExit [] left ({ pt with phase := second } : SourcePt)) = move.ended.map (consumeOf f.readAct) := owed
  refine ⟨e, mem, call, exit, opens, _, [], [], [], [], b', out', {
    acts := ⟨[], by rw [acts_]; simp, .refl _⟩
    early := fun _ mem => (within.leaves (by simpa using mem)).elim
    leaves := fun pre root post eq => (within.leaves (root := root) (by
      have there := List.mem_append_right pre (List.mem_cons_self (a := Act.leave root) (l := post))
      rw [← eq] at there
      simpa using there)).elim
    bound := fun _ no => nomatch no
    extras := fun _ no => nomatch no
    leads := .inr ⟨left, by rw [dst]; rfl⟩
    hidden := fun _ no => nomatch no
    along := along2
    places := fun r => by rw [placed, stands1]
    left := {
      valid := by rw [owes]; exact valid
      beside := by
        rw [owes, emptied_ended]
        exact ⟨fun r _ => (holed.alike.root r trivial).symm, fun x n _ => (holed.alike.act x n trivial).symm⟩
      apart := fun _ no => nomatch no
      owned := fun _ no => nomatch no } }⟩

end Holding

end FormsProof

end Kernel
