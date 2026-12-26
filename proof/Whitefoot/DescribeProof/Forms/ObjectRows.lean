import Whitefoot.DescribeProof.Forms.HandleSlot
import Whitefoot.DescribeProof.Forms.Hidden
import Whitefoot.DescribeProof.Forms.PlainRows

/-!
# The row that makes an object or a further handle (part L8, #2123)

Such a row evaluates one atom and ends with the creation, or reads the handle the
atom's reference selects and ends with the share (`does_object`). The acts of the
atom lead to an arrival with the row's store and the validity of its records
(`ObjectRow`). The row's kind of object is a shared one: no other has an event of
the ownership program (`created_shared`). A handle that goes to the statement's
hidden slot is apart from what that arrival names (`slot_apart`), so the two ends
of the row lead to one that agrees with the machine (`slot_taken`).
-/

namespace Kernel

/-! ## The kind of a creation -/

namespace WaitingCreate

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {k : ObjKind} {w : Owned → List ObjId}
  {v : Owned} {d : Place} {n : P}

/-- A realized row makes a shared object. -/
theorem created_shared (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (hres : R.result m st f = .ok store evs (.create k w v d n)) : k = .shared := by
  obtain ⟨fn, j, _, rz⟩ := realizes_at reach.1 run
  unfold Realized.result at hres
  rw [hres] at rz
  obtain ⟨c, input, node, _, acts, _⟩ := stepRealizes_ok rz
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  unfold controlMatches at control
  cases k with
  | shared => rfl
  | frozen => simp at control
  | word => simp at control

end WaitingCreate

namespace FormsProof

open DescribeProof StateProof

section Object

variable {R : Reader} {src : SourceProgram} {env : Env} {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done acts : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
  {written : Tree → Tree} {acc : List RowEvent}

/-! ## The row's walk -/

/-- An atom of the statement, evaluated. -/
theorem does_atom {Post : Store → List RowEvent → Control SourcePt → Prop}
    (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel written) {ak : List Tree}
    (inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn) {name x : String}
    (gives : atomActs rd name fuel (.node "atom" ak) = some (acts, x))
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ acts))
    {k : Held → Row SourcePt}
    (stood : Stood R src m s f st0 strand
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) k) acc done a)
    (rest : ∀ h b out acc, Along R src m prior s f st0 inputs (done ++ acts) b out →
      ActsTaken (R.setting src) (st0.applyAll done) acts a b held out →
      Stood R src m s f st0 strand (k h) acc (done ++ acts) b →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        contentIn (evalAll (R.setting src) v (st0.applyAll (done ++ acts))) ((st0.applyAll (done ++ acts)).canon x) =
          some h) →
      Does strand.reach Post (R.SiteReached src) (k h) b.store acc) :
    Does strand.reach Post (R.SiteReached src)
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) k) a.store acc := by
  have same : withExpr (Q := SourcePt) (R.params src) (R.source src) f.readAct rd.names fuel
        (atomExpr (.node "atom" ak)) =
      withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) := by
    funext k
    simp only [withExpr, atomExpr, Tree.kids]
  have gives' : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name
      (atomExpr (.node "atom" ak)) = some (acts, x) := by
    simp only [exprActs, atomExpr, Tree.kids]
    exact gives
  rw [← same] at stood ⊢
  exact does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside gives' along edge stood rest

variable (R src m prior s f st0 inputs strand acts) in
/-- The end of a row that makes an object or shares a handle, before its event:
the acts of its operand lead to an arrival with the row's store and the validity
of its records, and the handle goes to `d`. -/
def ObjectRow (d : Place) (n : SourcePt) (t : Store) (events : List RowEvent) (c : Control SourcePt) : Prop :=
  ∃ a out, Along R src m prior s f st0 inputs acts a out ∧ a.store = t ∧
    ValidAs m s f.readAct events (st0.applyAll acts) a ∧
    ((∃ kind walk v, c = .create kind walk v d n) ∨ ∃ o, c = .share o d n)

theorem object_apart {why : String} (mem : why ∈ ["an object's value that is a reference",
      "a share of a place that holds no handle", "a share of a value that is no reference to a handle"]) :
    stuckOwner why ≠ some .operations := by
  revert why
  decide +kernel

/-- What such a row does. -/
theorem does_object (row : AtRow R src env m prior s f st0 strand fn pt pi rd fuel written) {ak : List Tree}
    (inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn) {name x : String}
    (gives : atomActs rd name fuel (.node "atom" ak) = some (acts, x))
    (along : Along R src m prior s f st0 inputs [] a held) (edge : OnEdge R src f st0 acts)
    (op : ObjectOp) (d : Place) (n : SourcePt)
    (stood : Stood R src m s f st0 strand
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) fun h => op.apply h d n)
      acc [] a) :
    Does strand.reach (ObjectRow R src m prior s f st0 inputs acts d n) (R.SiteReached src)
      (withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) fun h => op.apply h d n)
      a.store acc := by
  refine does_atom row inside gives along edge stood fun h b out acc along' _ stood' _ => ?_
  rw [List.nil_append] at along' stood'
  cases op with
  | create kind walk =>
    cases h with
    | owned v => exact does_finish ⟨b, out, along', rfl, stood'.valid, .inl ⟨kind, walk, v, rfl⟩⟩
    | ref _ _ => exact does_outside fun owner => absurd owner (object_apart (by simp))
    | range _ _ _ => exact does_outside fun owner => absurd owner (object_apart (by simp))
  | share =>
    cases h with
    | owned _ => exact does_outside fun owner => absurd owner (object_apart (by simp))
    | range _ _ _ => exact does_outside fun owner => absurd owner (object_apart (by simp))
    | ref q support =>
      show Does _ _ _ (Row.read q _) _ _
      rcases walks_read (P := SourcePt) strand.reach b.store q with ⟨y, _, walk⟩ | ⟨why, owner, walk⟩
      · refine does_walk
          (fin := .gives b.store [.access { kind := .read, place := q.redirectBy strand.reach.redirect } none] y) walk (fun t' events z eq => ?_) fun why eq => nomatch eq
        cases eq
        have valid : ValidAs m s f.readAct
            (acc ++ [.access { kind := .read, place := q.redirectBy strand.reach.redirect } none])
            (st0.applyAll acts) b :=
          (validAs_reads fun e mem => by
            rw [List.mem_singleton.1 mem]
            rfl).2 stood'.valid
        dsimp only
        split
        · exact does_finish ⟨b, out, along', rfl, valid, .inr ⟨_, rfl⟩⟩
        · exact does_outside fun owner => absurd owner (object_apart (by simp))
      · refine does_walk (fin := .stops why) walk (fun _ _ _ eq => nomatch eq) fun why' eq owner' => ?_
        cases eq
        rw [owner] at owner'
        cases owner'

/-! ## The hidden slot -/

theorem constant_slot (c : String) (pos : SPos) : State.constRootName c ≠ hiddenName "result" pos := by
  intro same
  have same := congrArg String.toList same
  unfold State.constRootName hiddenName binderName at same
  have one : "const ".toList = 'c' :: "onst ".toList := by decide +kernel
  have two : ("#" ++ "result").toList = '#' :: "result".toList := by decide +kernel
  simp only [String.toList_append] at same two
  rw [one, two] at same
  exact absurd (List.cons.inj same).1 (by decide)

/-- Acts that place no root give none the slot's name. -/
theorem unnamed_slot (rootless : DescribeProof.Formed.Rootless done) (apart : SlotsApart st0) (pos : SPos) :
    ∀ r ∈ (st0.applyAll done).roots, r.1 ≠ hiddenName "result" pos := by
  intro r mem
  rcases rootless_roots rootless st0 r mem with ⟨r', mem', same⟩ | ⟨c, same⟩
  · rw [← same]
    exact (apart r' mem').2 pos
  · rw [same]
    exact constant_slot c pos

theorem slot_reserved (pos : SPos) : ¬ OpenName (hiddenName "result" pos) :=
  hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) pos

/-- The statement's slot is apart from what the arrival at the end of its row
names. -/
theorem slot_apart {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env) (plain : m.Plain)
    {events : List RowEvent} {c : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok a.store events c)
    (rootless : DescribeProof.Formed.Rootless done) (apart : SlotsApart st0)
    (places : OwnPlaces f.act (st0.applyAll done) a) (pos : SPos) :
    SlotApart (st0.applyAll done) (m.emit s (events.map RowEvent.toEvKind)).trace a
      (.binding f.act (hiddenName "result" pos)) := by
  have reserved := slot_reserved pos
  have records := (SiteCode.rowAt_plain h.contexts.names f.point f.act).checked _ _ _ _ _ plain.store
    (fun _ none_ => by cases none_) row
  refine ⟨fun r v ts there targets => ?_, ?_, fun r mem p at_ is => ?_⟩
  · have open_ : v.Plain := records.2.1 r v there
    refine ⟨fun q mem => open_root reserved (open_ q ?_), fun q mem => open_root reserved (open_ q ?_)⟩
    · unfold Held.places
      rw [targets]
      exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem
  · have un := row_unreferred h plain row reserved (s := s) (act := f.act)
    rwa [afterRow_events] at un
  · exact unnamed_slot rootless apart pos r mem (places r mem p at_ _ is)

end Object

end FormsProof

end Kernel
