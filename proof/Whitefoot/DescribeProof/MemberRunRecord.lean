module

public import Whitefoot.DescribeProof.MemberRunSelected
public import Whitefoot.DescribeProof.Others.Places
public import Whitefoot.DescribeProof.ScopeTemps

/-!
# The arrival record used at a run

Separate entry parameters from atomic openings before comparing stores.
The record is obtained on the projection of the actual execution.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open ViewedArrivals Others

variable {R : Reader} {src : SourceProgram} {site : SourceSite} {fn : SourceFn}
  {m : Machine SourcePt} {prior : ReadOrigins.History} {s : StrandId} {f : Frame SourcePt}
  {a : ActId} {n : String}

/-- A binding read at its own place is one the first statement keeps, and has a
root in the state there. A parameter uses the entry store even if a later
statement has rebound it. Only an atomic root can use the list of opened
locations. -/
def FromRecord (R : Reader) (src : SourceProgram) (fn : SourceFn) (site : SourceSite)
    (act : ActId) (r : ArrivalRecord SourcePt) (a : ActId) (n : String) : Prop :=
  (a = act ∧ referentBinding n = none ∧ n ∈ bindingRoots fn ∧ ScopeRoots.Kept fn site.first 0 n ∧
    ∃ st ver, stateAt (R.symbolic src) (R.derives src) (SPt.of { fn := site.fn, pos := site.first }) = some st ∧
      st.rootVer n = some ver) ∨
  (∃ x ∈ fn.params, ∃ p, Parameters.PointsTo r.entry act x p ∧ p.root = .binding a n) ∨
  ∃ b key, AtomicPoints.RootAt fn b key ∧ AtomicPoints.Open fn.body b site.first 0 ∧
    (r.opened.lookup key = none ∧ a = act ∧ n = key ∨
      ∃ p, r.opened.lookup key = some p ∧ p.root = .binding a n)

private theorem fromRecord {r : ArrivalRecord SourcePt}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (at_ : (R.code src).siteAt f.point = some site) (form : site.form = .run)
    (body : (R.source src).fn? site.fn = some fn)
    (record : recordOf R src (m :: prior) s f.readAct = some r)
    (read : R.ReadsRoot src m prior s f (.binding a n)) :
    FromRecord R src fn site f.readAct r a n := by
  obtain ⟨eq, pos, _, phase, call⟩ := RunLaunches.site_point at_ form
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some body
  have name : fn.name = site.fn := by simpa using List.find?_some body
  let pt : SourcePt := { fn := site.fn, pos := site.first }
  have point : SPt.of f.point = SPt.of pt := by
    rw [SPt.of_plain (pt := pt) rfl]
    simp [SPt.of, eq, pos, phase, call, pt]
  obtain ⟨st, state, ⟨key, ver⟩, mem, p, place, root⟩ := read
  rw [point] at state
  obtain ⟨v, hv⟩ := RootPlaces.rooted mem
  have has : st.rootVer key = some v := hv
  change (R.reading src m prior s f).place key = some p at place
  rw [(Arrivals.reading_record record).2.1] at place
  unfold placesAt at place
  cases ref : referentBinding key with
  | none =>
    rw [ref] at place
    cases place
    obtain ⟨ha, hn⟩ := Root.binding.inj root
    subst a
    subst n
    rcases ScopeRoots.first_named R src accepts reads laws hf (pt := pt) name.symm rfl rfl state has with
      ⟨root, kept⟩ | ⟨b, same⟩ | ⟨k, same⟩
    · exact .inl ⟨rfl, ref, root, kept, st, v, state, has⟩
    · rw [same, referentBinding_referentName] at ref
      cases ref
    · rw [same, referentBinding_constant] at ref
      cases ref
  | some x =>
    rw [ref] at place
    dsimp only at place
    cases constant : constantOfRoot key with
    | some c =>
      rw [constant] at place
      cases place
      rw [rootPlace_of _ constant] at root
      cases root
    | none =>
    rw [constant] at place
    dsimp only at place
    rcases AtomicPoints.root_open R src accepts reads laws hf (pt := pt) name.symm rfl state has constant
        (by rw [ref]; exact fun no => by cases no) with ⟨z, param, id⟩ | ⟨b, origin, active⟩
    · rw [id, referentBinding_referentName] at ref
      have paramEq : z = x := Option.some.inj ref
      subst x
      cases found : r.opened.lookup key with
      | some q =>
        obtain ⟨c, u, saved⟩ := RootPlaces.record_named reads record _ (Opening.mem_of_lookup found)
        have saved : key = referentName (binderName u (c ++ [0])) := saved
        have same := congrArg referentBinding (id.symm.trans saved)
        rw [referentBinding_referentName, referentBinding_referentName] at same
        exact False.elim (RootTypes.param_binder reads hf param _ _ (Option.some.inj same))
      | none =>
        have undeclared : declaredInBody z = false := by
          have := RootTypes.param_char reads hf param (c := '@') (by decide)
          simpa [declaredInBody] using this
        rw [found, undeclared] at place
        exact .inr (.inl ⟨z, param, p, Parameters.referred_points place, root⟩)
    · refine .inr (.inr ⟨b, key, origin, active, ?_⟩)
      cases found : r.opened.lookup key with
      | some q =>
        rw [found] at place
        exact .inr ⟨p, place, root⟩
      | none =>
        obtain ⟨_, y, _, _, _, _, id⟩ := origin
        have keyEq : key = referentName (binderName y (b ++ [0])) := id
        rw [keyEq, referentBinding_referentName] at ref
        have declared : declaredInBody x = true := by
          rw [← Option.some.inj ref]
          unfold declaredInBody binderName
          rw [List.contains_iff_mem, String.toList_append, String.toList_append]
          exact List.mem_append_left _ (List.mem_append_right _ (by decide +kernel))
        rw [found, declared] at place
        cases place
        obtain ⟨ha, hn⟩ := Root.binding.inj root
        exact .inl ⟨rfl, ha.symm, hn.symm⟩

theorem runRecord {env : Env} {start : EntryStart} {received : start.Formed}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready (m.asStatements (R.code src)) s f)
    (at_ : (R.code src).siteAt f.point = some site) (form : site.form = .run)
    (body : (R.source src).fn? site.fn = some fn)
    (read : R.ReadsRoot src (m.asStatements (R.code src))
      (prior.map (Machine.asStatements (R.code src))) s f (.binding a n)) :
    ∃ r, recordOf R src ((m :: prior).map (Machine.asStatements (R.code src))) s f.readAct = some r ∧
      FromRecord R src fn site f.readAct r a n := by
  have mem : site ∈ (R.code src).sites := List.mem_of_find?_eq_some at_
  have sites : (R.code src).sites.isEmpty = false := by
    cases h : (R.code src).sites with
    | nil => rw [h] at mem; cases mem
    | cons => rfl
  obtain ⟨r, record, _⟩ := viewed_record sites ex ready
  exact ⟨r, record, fromRecord accepts reads laws at_ form body record read⟩

#print axioms runRecord

end Kernel.DescribeProof.MemberStacks
