module

public import Whitefoot.DescribeProof.Forms.PlaceNamed
public import Whitefoot.DescribeProof.Forms.ResumedMatch
public import Whitefoot.DescribeProof.Forms.ScrutineeRead

/-!
# The row of a match that evaluates its scrutinee (part L8, #2122)

`Here.opening_match` gives `match_takes` what the grammar and the reading say of
the statement. It holds of the statement's own row and of the second row of one
that moves a part, whose arms are those of the source (`row_arms`). A scrutinee
that calls a function has a row of another shape.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

section Opening

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- After the scrutinee's acts each root that holds a reference stands in the
binding of its name, and no reference goes into the binding the acts keep the
value in: they form and end references, and place no root. -/
theorem Here.scrutinee_spares (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain)
    (others : OthersKeep R src env m prior) {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {acts : List (Act (R.setting src))} {pos : SPos} {v tag : String} {e : Tree} {acc : List RowEvent}
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop} {u : Owned}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel tag e =
      some (acts, v)) (edge : OnEdge R src f st0 acts) (along : Along R src m prior s f st0 inputs acts b out)
    (path : ∃ next, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next b.store acc)
    (content : ∀ u', out u' → CoversUnder (R.setting src) (st0.applyAll acts) b u' →
      contentIn (evalAll (R.setting src) u' (st0.applyAll acts)) ((st0.applyAll acts).canon v) = some (.owned u))
    (tagged : tagOf u ≠ none) : Spares (st0.applyAll acts) f.readAct b (scrutineeName pos) := by
  obtain ⟨next, path⟩ := path
  rcases expr_eats gives with eats | ⟨pre, ty, rfl, rfl⟩
  · have comes := row.comes (done := []) h.along (by rw [List.nil_append]; exact edge) eats along.taken
    have store := (prefix_plain (SiteCode.rowAt_plain premises.contexts.names f.point f.act) plain.store path).2.1
    have reserved : ¬ OpenName (scrutineeName pos) := acting_reserved (w := "%scrutinee") (by decide +kernel) pos
    intro r mem q at_ value got refers
    obtain ⟨⟨r0, mem0, eq⟩, at0, got0, _⟩ := comes r mem q at_ value got refers
    have placed := others.placed s f h.ready st0 h.state r0 mem0 q (by rw [eq]; exact at0) (.inr ⟨value, got0, refers⟩)
    rw [eq] at placed
    exact ⟨congrArg Place.root placed, fun p inside => open_root reserved
      (store.get (p := q) got p (List.mem_append.2 inside))⟩
  · obtain ⟨after, listed⟩ := edge
    have formed := row.formed _ after listed
    obtain ⟨_, u', holds, covers⟩ := acts_covered row.laws along.taken row.wellFormed formed along.admits
    have is := last_literal row.laws row.wellFormed formed (content u' holds covers)
    cases is
    exact absurd rfl tagged

/-- **The row of a match goes on by the edge of the arm it enters**, where its
scrutinee calls no function. The row is the statement's own or the second of a
part move, and stands at the start of the machine's step. -/
theorem Here.opening_match (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (plain : m.Plain)
    (others : OthersKeep R src env m prior) {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} {pm : PartMove}
    (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written) (first : pt.phase = 0)
    (r : RowRead (R.stateParams src) fn f.point.pos s0 pm pi.stmt rd written) (kind : IsMatch pi.stmt)
    (arms : armsOf pi.stmt = armsOf s0.stmt)
    (uncalled : ∀ c, Matches pi.stmt c → callOf (R.params src) (R.source src) c = none ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none ∧
      objectOf (R.params src) (R.source src) c = none)
    (reads : ∀ near ≤ fuel, PlaceReads R src m prior s f st0 inputs strand fn rd near written)
    (forms : PlaceForms R src m prior s f st0 inputs strand fn rd fuel written)
    (begun : Begun R src m prior s f st0 inputs strand fn pt pi [] (R.reading src m prior s f) inputs) :
    Takes R src m prior s f st0 inputs strand fn pt pi rd fuel (R.reading src m prior s f).store [] := by
  obtain ⟨name, pos, phase, caller⟩ := pt
  obtain rfl : phase = 0 := first
  obtain rfl : pos = f.point.pos := row.pos
  have here := (h.listed premises.accepts premises.reads).2.2
  have grown := grown_at premises.reads h.mem h.stands
  obtain ⟨c, is, is0, whole, reached, moves⟩ := r.scrutinee premises.reads h.mem h.stands kind
  obtain ⟨call, declared, object⟩ := uncalled c is
  obtain ⟨measure, names⟩ := reads_own premises.reads h.mem row.reads
  have inside : (f.point.pos, written (dispatchedExpr c)) ∈ typedExprs fn := by
    rw [whole]
    exact FormsProof.dispatched_typed here h.stands grown is0
  obtain ⟨ty, exprTy⟩ := scrutinee_type here h.stands grown is0 premises.reads h.mem
  have type : rd.exprTy (dispatchedExpr c) = some ty := by rw [r.exprs, whole]; exact exprTy
  obtain ⟨loops, holds⟩ := is.kind
  have prods := r.back.prod
  have gives : pi.stmt.prod ≠ "give_stmt" := by rcases kind with kind | ⟨kind, _⟩ <;> rw [kind] <;> decide
  have self := is.self
  have self0 := is0.self
  have binds : ∀ k, bindsIn pi.stmt k = bindsIn s0.stmt k := fun k => by
    rw [arm_binds self loops holds, arm_binds self0 (prods ▸ loops) (prods ▸ holds), arms]
  have read0 := arms_read premises.reads h.mem h.stands self0 here is0.expr exprTy
  have fits := fun v => arms_fit premises.reads h.mem h.stands self0 here is0.expr exprTy premises.laws v
  rw [← arms] at read0 fits
  refine match_takes row premises.validity (reads fuel (Nat.le_refl _))
    (fun near eq => reads near (by rw [eq]; exact Nat.le_succ _)) forms is reached moves call declared object measure
    inside type (fun direct moved p of none_ => ?_) (fun p measured same v typed => ?_) fits read0
    (fun v typed heap tag parts is step i => value_full premises.laws v typed heap tag parts is step i)
    (fun _ x _ near acts q root place at_ => ?_)
    (fun acts v acc b out u gives edge along path content tagged =>
      h.scrutinee_spares premises plain others row.atReads gives edge along path content tagged)
    (fun k a at_ x inside eq => ?_) (fun k => Formed.own_stays h.stands (leavePhase k)) (fun k => ?_) begun
  · have same : dispatchedExpr c = c := by
      unfold dispatchedExpr
      rw [direct]
    rw [same] at inside type
    exact scrutinee_named premises.accepts premises.reads premises.laws h.fn_ row.reads of none_ inside type
  · obtain ⟨_, _, _, measured0⟩ := measured_words (m := pm) measured
    rw [← r.same] at measured0
    exact measure_untagged here h.stands grown is0 premises.reads h.mem measured0
      (by
        rw [← r.place p fun t e => by
          rw [e] at measured
          exact Bool.noConfusion (show false = true from measured), same, whole]) exprTy v typed
  · obtain ⟨rfl, b, root_, look⟩ := binding_place place
    obtain rfl := Option.some.inj (root_.symm.trans at_)
    exact (states_referents premises.laws (acceptedCodeFormed R src premises.accepts premises.reads)
      (Formed.accepted_wellFormed R src premises.accepts premises.reads premises.laws) _ _ h.state).own (names _ _ look)
  · have word : Word x.2 := by
      refine in_word premises.reads h.mem h.stands (k := k) x.2 ?_
      have same : bindsIn s0 k = bindsIn s0.stmt k := by
        unfold bindsIn armsOf
        simp only [self0]
      rw [same, ← binds k, arm_binds self loops holds, at_]
      exact List.mem_map.2 ⟨x, inside, rfl⟩
    have name : x.2 = "%scrutinee" := binder_name eq
    exact word.2 (by rw [name]; decide)
  · have same : boundIn pi.stmt k (f.point.pos ++ [k]) = boundIn s0.stmt k (f.point.pos ++ [k]) := by
      unfold boundIn
      rw [binds k]
    rw [same]
    exact arm_quiet h.stands (prods ▸ loops) (choice_quiet h.stands (prods ▸ loops) (prods ▸ gives) k)

end Opening

end Kernel.FormsProof
