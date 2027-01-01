module

public import Whitefoot.DescribeProof.MemberRunBinding
public import Whitefoot.DescribeProof.MemberRunOpening

/-!
# Physical sources of recorded selections

Undo the exchange at the machine that supplied the record. In particular
a range may supply its base even when the list of elements is empty.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open Others ViewedArrivals ReadyArrivalsProof

theorem placeNamed {v : Held} {p : Place} (mem : p ∈ v.places) : p.root ∈ v.rootsNamed := by
  cases v with
  | owned => cases mem
  | ref q ks =>
    change p ∈ q :: ks at mem
    rcases List.mem_cons.mp mem with rfl | key
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem key)
  | range base es ks =>
    change p ∈ es ++ base.toPlace :: ks at mem
    rcases List.mem_append.mp mem with element | rest
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem element))
    rcases List.mem_cons.mp rest with rfl | key
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem key))

theorem preimageBinding (xs : Members) {r : Root} {a : ActId} {x : String}
    (eq : viewNames xs r = .binding a x) : ∃ b, r = .binding b x := by
  have names := viewNames_rootMap xs
  cases r with
  | binding b n =>
    obtain ⟨d, same⟩ := names.binding b n
    exact ⟨b, congrArg (Root.binding b) (Root.binding.inj (same.symm.trans eq)).2⟩
  | state o => rw [names.state] at eq; cases eq
  | constant n => rw [names.constant] at eq; cases eq
  | frozen o => rw [names.frozen] at eq; cases eq
  | word o => rw [names.word] at eq; cases eq

variable {c : SiteCode} {u : Machine SourcePt} {act : ActId} {x : String} {p : Place}

def PhysicalSelection (u : Machine SourcePt) (act : ActId) (x : String) (p : Place) : Prop :=
  ∃ b q, viewNames u.running (.binding b x) = .binding act x ∧
    Parameters.PointsTo u.store b x q ∧ q.renamed (viewNames u.running) = p

theorem physicalSelection (sites : c.sites.isEmpty = false)
    (points : Parameters.PointsTo (u.asStatements c).store act x p) :
    PhysicalSelection u act x p := by
  obtain ⟨v, ts, get, targets, selected⟩ := points
  obtain ⟨r, eq⟩ := runningPreimage u.running (.binding act x)
  obtain ⟨b, rfl⟩ := preimageBinding _ eq
  simp only [Machine.asStatements, sites, Bool.false_eq_true, ↓reduceIte] at get
  change (u.store.renamed (viewNames u.running)).root? _ = _ at get
  rw [← eq, Store.root?_renamed (viewNames_injective _)] at get
  obtain ⟨w, old, rfl⟩ := Option.map_eq_some_iff.mp get
  let G := viewNames u.running
  have map : (w.renamed G).targets = w.targets.map (List.map (Place.renamed G)) := by
    cases w <;> rfl
  have base : (w.renamed G).basePlace = w.basePlace.map (Place.renamed G) := by
    cases w <;> rfl
  rw [map] at targets
  obtain ⟨ps, original, rfl⟩ := Option.map_eq_some_iff.mp targets
  rcases selected with member | range
  · obtain ⟨q, mem, same⟩ := List.mem_map.mp member
    exact ⟨b, q, eq, ⟨w, ps, old, original, .inl mem⟩, same⟩
  rw [base] at range
  obtain ⟨q, found, same⟩ := Option.map_eq_some_iff.mp range
  exact ⟨b, q, eq, ⟨w, ps, old, original, .inr found⟩, same⟩

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {s : StrandId} {prior : ReadOrigins.History} {r : ArrivalRecord SourcePt}

theorem entrySource (sites : (R.code src).sites.isEmpty = false)
    (ex : Execution (R.started src start received) env (u :: prior))
    (record : recordOf R src ((u :: prior).map (Machine.asStatements (R.code src))) s act = some r)
    (points : Parameters.PointsTo r.entry act x p) :
    let c := R.started src start received
    let view := Machine.asStatements (R.code src)
    Parameters.PointsTo (view (Machine.start c)).store act x p ∨
      ∃ t m before from_ g, t :: m :: before <:+ u :: prior ∧
        stepAt c env m from_ = some t ∧ Ready t s g ∧ g.readAct = act ∧
        (R.code src).between g.point = false ∧
        recordOf R src ((m :: before).map view) s act = none ∧
        t.strand? s ≠ m.strand? s ∧
        (s = from_.concerns ∨ m.strand? s = none ∧ ∃ e ∈ stepEvents m t, e.kind = .start s) ∧
        PhysicalSelection t act x p := by
  obtain ⟨t, rest, sub, path, store, initial | ⟨m, before, from_, f, rfl, missing, ready, key, step⟩⟩ :=
    firstStore ex record
  · subst rest
    change t = Machine.start (R.started src start received) at path
    rw [store, path] at points
    exact .inl points
  rw [store] at points
  obtain ⟨_, earlier⟩ := execution_tail path
  have turn := firstTurn sites earlier step (f := f) (s := s) (by rw [key]; exact missing) ready
  obtain ⟨g, raw, on, rfl⟩ := ready_viewed sites ready
  rw [frame_reads] at key
  exact .inr ⟨t, m, before, from_, g, sub, step, raw, key, on, missing,
    turn.1, turn.2, physicalSelection sites points⟩

theorem openingSource {key : String} (sites : (R.code src).sites.isEmpty = false)
    (ex : Execution (R.started src start received) env (u :: prior))
    (record : recordOf R src ((u :: prior).map (Machine.asStatements (R.code src))) s act = some r)
    (found : r.opened.lookup key = some p) :
    let view := Machine.asStatements (R.code src)
    ∃ t m before from_ a old x, t :: m :: before <:+ u :: prior ∧
      stepAt (R.started src start received) env m from_ = some t ∧
      a ∈ stepArrivals (view m) (view t) ∧ (s, act) = (a.strand, a.frame.readAct) ∧
      recordOf R src ((m :: before).map view) s act = some old ∧
      (key, x) ∈ (R.symbolic src).opens (PointReading.statement old.last) ∧
      PhysicalSelection t act x p := by
  obtain ⟨t, m, before, from_, a, old, x, sub, step, arrival, same, prev, opens, get⟩ :=
    openingStep ex record found
  exact ⟨t, m, before, from_, a, old, x, sub, step, arrival, same, prev, opens,
    physicalSelection sites (Parameters.referred_points get)⟩

#print axioms openingSource
#print axioms physicalSelection
#print axioms entrySource

end Kernel.DescribeProof.MemberStacks
