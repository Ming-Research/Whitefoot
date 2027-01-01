module

public import Whitefoot.DescribeProof.Expressions.ProjectedEntry
public import Whitefoot.DescribeProof.Expressions.ProjectedSlots
public import Whitefoot.DescribeProof.Expressions.WaitingRecords
public import Whitefoot.DescribeProof.EntryRecords

/-! # Placements that cannot fill a projected base (#2272)

A reference parameter keeps the place recorded at entry, even if the
binding is reassigned. An opening can override that placement only
with a state root. Neither can name this activation's reserved base.
-/

@[expose] public section

namespace Kernel.DescribeProof

open Others FormsProof StateProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

private theorem evaluating_outside (h : LandsAt w permits src env start received m)
    (so : DescribedSoFar (R := R) src env start received m prior) (active : EvaluatingFrame m s f) :
    EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct := by
  rcases active with ready | ⟨live, st, callers, _, _, _, _, found, calm, _, frames⟩
  · exact EntryRecords.reading_outside h so.execution ready
  have mem : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have read := read_own h found mem
  rcases frames_arrived prior m (fun _ _ sub => never_overlaps (h.earlier so.execution sub))
    so.execution live st (List.mem_of_find?_eq_some found) f mem with
    ⟨_, _, g, sub, ready, same⟩ | ⟨due, _⟩
  · rw [ExitOthers.strand_id found] at ready
    exact EntryRecords.outside_since_act h so.execution sub ready
      ((read_ready (h.suffix so.execution sub) ready).trans (same.trans read.symm))
  · exact (due calm).elim

/-- Separation concerns the row's reading alone. It does not assert
anything about the contents of the store at a later cut. -/
def ProjectedApart (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∀ root, referentBinding root ≠ none → ∀ p, (R.reading src m prior s f).place root = some p →
    ∀ name : String, p.root ≠ .binding f.readAct ("%" ++ name ++ " base")

theorem projected_apart (runs : Kernel.RunsAt w permits src env start received m)
    (covered : RunsCovered) (so : DescribedSoFar (R := R) src env start received m prior)
    (active : EvaluatingFrame m s f) : ProjectedApart R src m prior s f := by
  have outside := evaluating_outside runs.toLandsAt so active
  intro root ref p placed name eq
  have own : p = Place.binding f.readAct root → False := by
    intro same
    rw [same] at eq
    exact ref (by rw [(Root.binding.inj eq).2]; exact (projected_binding name).2)
  obtain ⟨x, refer⟩ := Option.ne_none_iff_exists'.mp ref
  let rec? := recordOf R src (m :: prior) s f.readAct
  change placesAt (R.reading src m prior s f).entry ((rec?.map (·.opened)).getD [])
    f.readAct referentBinding root = some p at placed
  unfold placesAt at placed
  rw [refer] at placed
  dsimp only at placed
  split at placed
  · rename_i q found
    cases placed
    cases hit : rec? with
    | none => simp [hit] at found
    | some r =>
      simp only [hit, Option.map_some, Option.getD_some] at found
      obtain ⟨o, state⟩ := WaitingCuts.recorded_states runs.toLandsAt covered so
        (fun _ ready => ready_plain runs ready) hit root p found
      rw [state] at eq
      cases eq
  · split at placed
    · exact own (Option.some.inj placed).symm
    · have away : outsideAct f.readAct p = true := by
        unfold referredPlace at placed
        split at placed
        · rename_i q ks get
          cases placed
          exact List.all_eq_true.1 (outside x _ [p] get rfl).1 p List.mem_cons_self
        · rename_i c es ks get
          cases placed
          exact List.all_eq_true.1 (outside x _ es get rfl).2 c.toPlace
            (by simp [Held.support, RefSupport.places, Held.base])
        · cases placed
      simp [outsideAct, eq] at away

theorem ProjectedApart.placed (apart : ProjectedApart R src m prior s f)
    {a : ArrivalAt (R.setting src)} (roots : RootsPlaced R src m prior s f a)
    {root : String} (ref : referentBinding root ≠ none) {p : Place} (found : a.place root = some p)
    (name : String) : p.root ≠ .binding f.readAct ("%" ++ name ++ " base") := by
  rcases roots root with same | ⟨_, _, state⟩
  · exact apart root ref p (same.symm.trans found) name
  · rw [state] at found
    cases found
    intro eq
    cases eq

/-- Each write of an exchange can be checked at its own valuation.
It need not pick the same route as the earlier read. -/
theorem ProjectedApart.write (apart : ProjectedApart R src m prior s f)
    {fn : SourceFn} (reads : R.Reads src) (mem : fn ∈ (R.source src).fns)
    {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {v : SValuation}
    (laws : StateLaws (R.setting src)) (wf : S.WellFormed = true)
    (cover : CoversUnder (R.setting src) S a v) (roots : RootsPlaced R src m prior s f a)
    {act : Act (R.setting src)} (formed : act.formedIn S = true)
    {root name : String} {p : Place} {h : Option Held}
    (at_ : WrittenAt S v a p h act) (into : OwnWriteApart.WritesInto S v root act)
    {t : Store} (put : a.store.put p h = some t)
    (named : ∀ z ver, S.rootVer z = some ver →
      RootTypes.Named (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase z)
    (empty : a.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none) :
    t.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  by_cases own : referentBinding root = none
  · exact write_keeps_projected reads mem laws wf cover roots own formed at_ into put named empty
  obtain ⟨_, _, _, _, place, same⟩ := OwnWriteApart.written_root laws wf cover formed at_ into put
  exact put_keeps_vacancy put (fun _ eq => (apart.placed roots own place name (same.symm.trans eq)).elim) empty

end Kernel.DescribeProof
