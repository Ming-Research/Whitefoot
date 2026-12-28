import Whitefoot.DescribeProof.Expressions.RowReads
import Whitefoot.DescribeProof.Forms.Closing
import Whitefoot.DescribeProof.Forms.Holding
import Whitefoot.DescribeProof.Forms.ListDelivery
import Whitefoot.DescribeProof.Forms.Moving
import Whitefoot.StateProof.Writes

/-!
# The operand of an object event in a return list (part L8, #2122)

An operand may consume a binding, including a held operand on the
second row. It cannot consume a list slot. Its acts give the row's store
before the control, including every earlier result. A share has one
additional read, which leaves the validity of references unchanged.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof DescribeProof.Formed StateProof

section Slots

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {act : ActId} {i : Nat}

/-- A written path stays under the placed root, including a path
selected through an element of a captured range. -/
private theorem written_root (laws : StateLaws σ) {v : SValuation}
    (covers : CoversUnder σ st a v) {next : State σ} {root old : String}
    {ty : σ.Ty} {base p : Place} {q : Path} {h : Option Held}
    (w : Writes.Wrote st next a v root old ty base p q h) : p.root = base.root := by
  have lands := w.lands
  unfold Writes.Lands at lands
  cases hf : st.formal? root with
  | none =>
    have plain : st.projectionOf root = none := by unfold State.projectionOf; rw [hf]; rfl
    rw [plain] at lands
    rw [show p = ⟨base.root, base.path ++ q⟩ from lands]
  | some d =>
    rw [projection_of_formal hf] at lands
    by_cases mode : d.mode.isSome = true
    · rw [ite_eq_left mode] at lands
      dsimp only at lands
      obtain ⟨b, es, ks, j, e, tail, capture, found, _, atP⟩ := lands
      obtain ⟨z, located, agree⟩ := covers.2.2.2.1 (root, old) (mem_of_lookup _ w.rootVer)
      have same : a.place root = some z := located
      rw [w.place] at same
      cases same
      unfold RootAgreement at agree
      rw [hf] at agree
      dsimp only at agree
      obtain ⟨c, _, parts⟩ := Iterations.formalParts_of laws agree
      rw [parts.capture] at capture
      cases capture
      have held := parts.held
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at held
      obtain ⟨⟨⟨_, eq⟩, _⟩, _, _, all⟩ := held
      have cov := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 all e (List.mem_of_getElem? found))
      rw [atP, eq]
      exact (StateProof.covers_iff.1 cov.1).1
    · rw [ite_eq_right mode] at lands
      rw [show p = ⟨base.root, base.path ++ q⟩ from lands]

private theorem operand_slot (laws : StateLaws σ) (wf : st.WellFormed = true)
    {op : Act σ} (formed : op.formedIn st = true) (quiet : rooting op = false)
    {v : SValuation} (covers : CoversUnder σ st a v)
    (taken : ActTaken σ st v a b op)
    (off : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ (listSlot act i).root) :
    b.store.get? (listSlot act i) = a.store.get? (listSlot act i) := by
  cases op with
  | write root path kind ver =>
    have known : kind ≠ .effect := of_decide_eq_false (show decide (kind = .effect) = false from quiet)
    obtain ⟨p, h, _, there, gives, put, _⟩ := taken
    obtain ⟨old, _, _, _, w⟩ := Writes.write_wrote laws wf covers formed rfl rfl there gives
      (fun eq => absurd eq known) put
    apply get?_put_apart put
    apply overlaps_root
    rw [written_root laws covers w]
    exact off (root, old) (mem_of_lookup _ w.rootVer) _ w.place
  | through ref path kind ver =>
    have known : kind ≠ .effect := of_decide_eq_false (show decide (kind = .effect) = false from quiet)
    obtain ⟨t, p, h, _, sel, one, _, there, gives, put, _⟩ := taken
    obtain ⟨_, _, targets, rest⟩ := Writes.selected_split one
    obtain ⟨old, _, _, _, w⟩ := Writes.through_wrote wf covers formed targets sel rest rfl rfl rfl
      there gives (fun eq => absurd eq known) put
    apply get?_put_apart put
    apply overlaps_root
    rw [written_root laws covers w]
    exact off (t.root, old) (mem_of_lookup _ w.rootVer) _ w.place
  | constant | declare | atomic | binder | leave => cases quiet
  | branch => exact congrArg (fun z : ArrivalAt σ => z.store.get? (listSlot act i)) taken.2.2
  | _ => exact congrArg (fun z : ArrivalAt σ => z.store.get? (listSlot act i)) taken.1

/-- No intermediate store needs to agree with the initial one at an
owner the operand consumed. Only the reserved slot is compared. -/
theorem keeps_slot (laws : StateLaws σ) {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (admits : ∃ v, prior v ∧ CoversUnder σ st a v)
    (rootless : Rootless acts)
    (off : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → p.root ≠ (listSlot act i).root) :
    b.store.get? (listSlot act i) = a.store.get? (listSlot act i) := by
  induction acts generalizing st a prior with
  | nil => cases taken; rfl
  | cons op acts ih =>
    obtain ⟨mid, _, head, tail⟩ := taken_split [op] taken
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have first := rootless_cons (rootless op List.mem_cons_self) rootless_nil
    have one : st.actsFormed [op] = true := by simp [State.actsFormed, formed.1]
    obtain ⟨wf', admitted⟩ := acts_covered laws head wf one admits
    have stay := (acts_keep laws head wf one admits).2.2
    obtain ⟨v, holds, covers⟩ := admits
    obtain ⟨batch, fresh, did⟩ := prepare_one head v holds covers
    refine Eq.trans (ih tail wf' formed.2 admitted (fun x hx => rootless x (List.mem_cons_of_mem _ hx)) ?_)
      (operand_slot laws wf formed.1 (rootless op List.mem_cons_self) (coversUnder_supply batch fresh covers) did off)
    intro r mem p at_
    obtain ⟨r', mem', same⟩ := rootless_roots first st r mem
    rw [stay _ (unplaced first _), ← same] at at_
    exact off r' mem' p at_

end Slots

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 stmt : Tree}
  {st0 : State (R.setting src)} {inputs out : SValuation → Prop} {a : ArrivalAt (R.setting src)}
  {acts : List (Act (R.setting src))} {events : List RowEvent} {c : Control SourcePt}
  {rd : ActReads (R.setting src)} {fuel i : Nat} {written : Tree → Tree}

/-- The reference was present at the start of the operand. Its last
binding is recorded by the trace through the end of this row. -/
theorem argument_refs (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (others : OthersKeep R src env m prior) (here : Here R src m prior s f strand fn s0 st0 inputs)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok a.store events c)
    (along : Along R src m prior s f st0 inputs acts a out) (formed : st0.actsFormed acts = true)
    (eating : Eating acts) :
    RefsLast (st0.applyAll acts) f.readAct (m.emit s (events.map RowEvent.toEvKind)).trace a := by
  have logged := row_logged premises free reach here.ready here.at_ ran
  have from_ := acts_comes premises.laws along.taken here.wellFormed formed along.admits eating
  intro r mem p at_ held there refers
  obtain ⟨⟨r', mem', same⟩, placed, got, _⟩ := from_ r mem p at_ held there refers
  have home := others.placed s f here.ready st0 here.state r' mem' p (by rw [same]; exact placed)
    (.inr ⟨held, got, refers⟩)
  rw [same] at home
  subst p
  refine ⟨rfl, fun _ => ?_⟩
  cases targets : held.targets with
  | none => rw [targets] at refers; cases refers
  | some ts =>
    have look : a.store.root? (.binding f.readAct r.1) = some held := there
    obtain ⟨j, _, last, _⟩ := logged _ held ts look targets
    rw [afterRow_events] at last
    exact ⟨j, last⟩

/-! ## The argument and its control

The control cases follow #2123's ObjectRows at f0d7910657.
The list row starts at the point itself and has no declaration.
-/

private theorem object_apart {why : String} (mem : why ∈ ["an object's value that is a reference",
      "a share of a place that holds no handle", "a share of a value that is no reference to a handle"]) :
    stuckOwner why ≠ some .operations := by
  revert why
  decide +kernel

variable (R src m prior s f st0 inputs acts) in
/-- The control uses the result slot at the ordinal just evaluated. -/
def Argument (i : Nat) (next : SourcePt) (t : Store) (events : List RowEvent) (c : Control SourcePt) : Prop :=
  ∃ a out, Along R src m prior s f st0 inputs acts a out ∧ a.store = t ∧
    ValidAs m s f.readAct events (st0.applyAll acts) a ∧
    ((∃ kind walk v, c = .create kind walk v (listSlot f.readAct i) next) ∨
      ∃ o, c = .share o (listSlot f.readAct i) next)

/-- Evaluate the argument even if the row stops before reaching the control. -/
theorem object_argument (premises : DescribePremises w permits src env start received)
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (row : AtReads R src env start m prior s f st0 strand fn stmt rd fuel written)
    {ak : List Tree} (inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn)
    {tag y : String} (gives : atomActs rd tag fuel (.node "atom" ak) = some (acts, y))
    (edge : OnEdge R src f st0 acts) {op : ObjectOp} {next : SourcePt}
    (steps : Code.rowAt (R.code src) f.point f.act =
      withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak)
        fun h => op.apply h (listSlot f.readAct i) next) :
    Does strand.reach (Argument R src m prior s f st0 inputs acts i next) (R.SiteReached src)
      (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  have same : withExpr (Q := SourcePt) (R.params src) (R.source src) f.readAct rd.names fuel
        (atomExpr (.node "atom" ak)) =
      withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) := by
    funext k
    simp only [withExpr, atomExpr, Tree.kids]
  have gives' : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel tag
      (atomExpr (.node "atom" ak)) = some (acts, y) := by
    simp only [exprActs, atomExpr, Tree.kids]
    exact gives
  have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand)
    premises.validity
  rw [steps, ← same] at stood ⊢
  refine does_expr row.expressions row.ready row.at_ row.fn_ row.reads inside gives' here.along edge stood
    fun h b out acc along' _ stood' _ => ?_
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
          (fin := .gives b.store [.access { kind := .read, place := q.redirectBy strand.reach.redirect } none] y) walk
          (fun t' events z eq => ?_) fun why eq => nomatch eq
        cases eq
        have valid : ValidAs m s f.readAct
            (acc ++ [.access { kind := .read, place := q.redirectBy strand.reach.redirect } none])
            (st0.applyAll acts) b :=
          (validAs_reads fun e mem => by
            rw [List.mem_singleton.1 mem]
            rfl).2 stood'.valid
        split
        · exact does_finish ⟨b, out, along', rfl, valid, .inr ⟨_, rfl⟩⟩
        · exact does_outside fun owner => absurd owner (object_apart (by simp))
      · refine does_walk (fin := .stops why) walk (fun _ _ _ eq => nomatch eq) fun why' eq owner' => ?_
        cases eq
        rw [owner] at owner'
        cases owner'

variable (R src env m prior s f strand) in
/-- These stages go on in the same activation. Held bindings leave in
the symbolic edge, without a scope-exit control in the machine. -/
def Continues : Prop :=
  Does strand.reach (fun _ _ ctl =>
    (∀ rs, ctl ≠ .ret rs) ∧ (∀ names rel n, ctl ≠ .scopeExit names rel n) ∧
    ∀ m1 st1 g, stepBy (R.code src) env m s = some m1 → m1.strand? s = some st1 →
      st1.goesOn = some g → R.EdgeTaken src m prior s f g m1 st1 m1.view [])
    (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store []

/-- Both rows that can make a handle use the same argument proof.
Only a second row needs a proof that its held operands may leave. -/
theorem object_takes {es : List Tree} {e : Tree} {second : Bool} {x : String} {ty : (R.setting src).Ty}
    {edge : SymEdge (R.setting src)} {gone : List String}
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R src env m prior) (here : Here R src m prior s f strand fn s0 st0 inputs)
    (row : AtReads R src env start m prior s f st0 strand fn stmt rd fuel written)
    (stageAt : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (item : es[i]? = some e)
    (name : (listedValues (R.params src) (R.stateParams src) (R.source src) fn.name f.point.pos (scopeAt fn f.point.pos) es)[i]? = some x)
    {ak : List Tree} (inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn)
    {tag y : String} (gives : atomActs rd tag fuel (.node "atom" ak) = some (acts, y))
    {op : ObjectOp} (steps : Code.rowAt (R.code src) f.point f.act =
      withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak)
        fun h => op.apply h (listSlot f.readAct i) { f.point with phase := afterListed es.length i })
    (typed : ∀ obj, typedHeld (R.setting src) (.owned (.handle obj)) ty = true)
    (left : ∀ z ∈ gone, (R.reading src m prior s f).place z = some (.binding f.readAct z) ∧ st0.formal? z = none)
    (spent : ∀ t evs ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t evs ctl →
      ∀ z ∈ gone, Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace (.binding f.readAct z))
    (member : edge ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (made : edge.acts = (acts ++ [.own x ty]) ++ gone.map .leave)
    (dst : edge.dst = { f.point with phase := afterListed es.length i })
    (noCall : edge.call = none) (noExit : edge.exit = none) (noState : edge.opens = []) :
    Continues R src env m prior s f strand ∧ Fills R src env m s f strand i es.length (some ty) := by
  have eatsArg := atom_eats gives
  have all : Eating (acts ++ [.own x ty]) := eating_append eatsArg (eating_one rfl)
  have onEdge : OnEdge R src f st0 (acts ++ [.own x ty]) := by
    obtain ⟨_, begins, mem⟩ := (here.listed premises.accepts premises.reads).2.1 edge member
    obtain ⟨after, eq⟩ := begins.1 _ _ made all.rootless.plain
    exact ⟨after, eq ▸ mem⟩
  have does := object_argument premises here row inside gives onEdge.before steps
  have result : ∀ t evs ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok t evs ctl → ∃ b held o, Along R src m prior s f st0 inputs acts b held ∧
        HandleRow R src m f strand b.store evs i { f.point with phase := afterListed es.length i } o := by
    intro t evs ctl ran
    obtain ⟨b, held, along, rfl, _, control⟩ := does.ok ran
    rcases control with ⟨kind, walk, v, rfl⟩ | ⟨o, rfl⟩
    · exact ⟨b, held, _, along, .inl ⟨kind, walk, v, ran, rfl⟩⟩
    · exact ⟨b, held, o, along, .inr ran⟩
  refine ⟨⟨fun t evs ctl ran => ?_, does.2⟩, ?_⟩
  rotate_left
  · intro t evs ctl ran m1 st1 step found
    obtain ⟨b, held, o, along, handle⟩ := result _ _ _ ran
    have step' := (stepBy_started (R.started src start received) env m s).trans step
    obtain ⟨goes, _⟩ := handle_step premises free reach here step' handle
    obtain ⟨on, owed⟩ := goes _ found
    refine ⟨on, ?_⟩
    rw [owed]
    have same : Earlier f.readAct i m.store b.store := by
      obtain ⟨tail, transfer⟩ := onEdge.before
      have formed := row.formed _ tail transfer
      exact fun j _ => keeps_slot premises.laws along.taken here.wellFormed formed along.admits eatsArg.rootless
        (slot_unplaced premises others here j)
    exact handle_filled premises free reach here step' handle same
      (fun t eq => by cases eq; exact typed o)
  obtain ⟨b, held, along, rfl, valid, control⟩ := does.ok ran
  refine ⟨?_, ?_, ?_⟩
  · rcases control with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ eq => nomatch eq
  · rcases control with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ _ _ eq => nomatch eq
  intro m1 st1 g step found on
  have step' := (stepBy_started (R.started src start received) env m s).trans step
  have handle : ∃ o, HandleRow R src m f strand b.store evs i { f.point with phase := afterListed es.length i } o := by
    rcases control with ⟨kind, walk, v, rfl⟩ | ⟨o, rfl⟩
    · exact ⟨_, .inl ⟨kind, walk, v, ran, rfl⟩⟩
    · exact ⟨o, .inr ran⟩
  obtain ⟨o, handle⟩ := handle
  obtain ⟨after, transfer⟩ := onEdge
  have formed := row.formed _ after transfer
  have before := formed
  rw [actsFormed_append, Bool.and_eq_true] at before
  have stay := (acts_keep premises.laws along.taken here.wellFormed before.1 along.admits).2.2
  have places := fun r => stay r (unplaced eatsArg.rootless r)
  refine object_finished premises free reach within row.writes here stageAt item name step' handle ?_
    ⟨after, transfer⟩ eatsArg.rootless others along places typed valid
    (fun _ => argument_refs premises free reach others here ran along before.1 eatsArg)
    ?_ member made dst noCall noExit noState found on
  · intro j _
    exact keeps_slot premises.laws along.taken here.wellFormed before.1 along.admits eatsArg.rootless
      (slot_unplaced premises others here j)
  · intro z hz
    exact ⟨(places z).trans (left z hz).1,
      acts_formal? premises.laws here.wellFormed formed (holding_eats all) (left z hz).2,
      spent _ _ _ ran z hz⟩

end Kernel.FormsProof.ListStage
