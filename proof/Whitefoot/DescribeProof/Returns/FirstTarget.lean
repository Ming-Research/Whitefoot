import Whitefoot.DescribeProof.Expressions.PlaceReads
import Whitefoot.DescribeProof.Returns.SavedSelection

/-!
# The first operand's place before a source or host update
-/

namespace Kernel.DescribeProof.Returns

open FormsProof

/-- Identify the place by the place walk, before the final read or
marked take. Replaying the row with the same value alone would lose
which of two equal-valued slots the caller chose. -/
theorem first_target {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos} {written : Tree → Tree}
    {h : RunsAt w permits src env start received m} {tries : AttemptsMatch w src env start received}
    {ready : Ready m s f} {found : m.strand? s = some strand} {plain : strand.reach.redirect = []}
    {writes : WritesTake R src env start m prior} {fuel fuel' : Nat}
    (reads : PlacesTo (takingWalk h tries ready found plain writes) fn rd q written fuel)
    {p : Tree} (is : p.prod = "place") (typed : (q, written (placeExpr p)) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written p) {name x : String} {at_ : PlaceAt}
    {acts later : List (Act (R.setting src))} {act : Act (R.setting src)}
    (place : placeActs rd name fuel' p = some (acts, at_)) (reading : at_.reading x = some act)
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (formed : act.formedIn (st.applyAll acts) = true)
    (edge : EdgeOf R src m prior s f (acts ++ act :: later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    {enter : Place → Held → Row SourcePt} {moves : Bool} {acc : List RowEvent}
    (row : RowAt R src m s f strand True
      (takeUpdated (R.params src) (R.source src) f.readAct rd.names fuel p moves enter) acc st b)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl) :
    ∃ (z : KeyedPlace) (c : ArrivalAt (R.setting src)) (out : SValuation → Prop) y t own,
      ActsTaken (R.setting src) st acts b c held out ∧
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) c v →
        at_.Reads (st.applyAll acts) c v z ∧ at_.Keys (st.applyAll acts) v z.keys) ∧
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (enter z.place y) t own ∧
      (c.store = t ∨ Took z.place own ∧ SameOff z.place c.store t) := by
  have evaluated := reads.places fuel (Nat.le_refl _) p is (.inl typed) origin fuel' name acts at_ place
    (act :: later) st b held acc (fun z => .read z.place fun _ => .outside "") edge placed (by
      refine ⟨row.valid, .inr ⟨_, ?_, row⟩⟩
      unfold takeUpdated
      refine (Seen.operands.operands _ _ _ _ _).2.1 _ _ _ fun z => ?_
      cases moves
      · exact .read _ fun _ => .done _
      · exact .taken z.place (enter z.place))
  obtain ⟨u, path, _, same⟩ := row.stands
  obtain rfl := same trivial
  unfold takeUpdated at path
  obtain ⟨fin, one, pass⟩ := ends_place (P := SourcePt) (r := strand.reach) (R.params src)
    (R.source src) f.readAct rd.names fuel p b.store
  cases fin with
  | stops why =>
    have ok := (CutRow.path_runs path).symm.trans ran
    cases (one _ acc).symm.trans ok
  | gives now evs z =>
    have next := prefix_after path (pass _)
    obtain ⟨y, t, a, v, there, _, rest, _, off⟩ :=
      target_access h tries ready found plain (moves := moves) (p := z.place) (k := enter z.place) next
    cases evaluated with
    | stops why walk _ => cases Walks.unique one walk
    | gives es z' _ c out walk taken _ says _ _ =>
      have eq := Walks.unique one walk
      obtain ⟨stores, _, key⟩ := WalkEnd.gives.inj eq
      rw [← key] at says
      rw [stores] at there off
      refine ⟨z, c, out, y, t, _, taken, ?_, rest, off⟩
      intro u hu covers
      obtain ⟨readsAt, keys⟩ := says u hu covers
      exact ⟨readsAt there (reading_inUse reading formed), keys⟩

end Kernel.DescribeProof.Returns
