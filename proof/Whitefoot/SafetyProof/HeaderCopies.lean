module

public import Whitefoot.DescribeProof.Expressions.LengthCounts
public import Whitefoot.CallProof.HandBackCaptures
public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.SafetyProof.HeaderValues
public import Whitefoot.SafetyProof.FirstReturn
public import Whitefoot.SafetyProof.LaunchInputs
public import Whitefoot.SafetyProof.LaunchPrepared

/-! # The endpoint and holder reads of one edge into a counted launch -/

@[expose] public section

namespace Kernel.MemberEntry

/-- The actual row resolves each endpoint separately, using the same
home function as the copies, before the strand redirects any place. -/
private theorem headerRoutes {code : SiteCode} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}
    (act : ActId) (absent : code.siteAt pt = none)
    (role : pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧ code.hasMember w = true)
    (body : code.base.source.fn? pt.fn = some f) (phase : pt.phase = 2)
    (site : code.isLoop pt.fn pt.pos = true) (info : posInfo f pt.pos = some pi) :
    let home := homeIn pt.inside act
    let binder := loopBinder pi.stmt pt.pos
    let upper := hiddenName "upper" pt.pos
    ∃ next leave, code.rowAt pt act = headerReads (Place.binding (home binder) binder)
      (Place.binding (home upper) upper) home (usedRefs f [pt.pos]) next leave ∧
        leave.refs = [] ∧
        ((∀ lo hi vs, ∃ inside, (next lo hi vs).caller = some (.launch (some (lo,hi)) vs inside)) ∨
          ∀ lo hi vs, (next lo hi vs).refs = []) := by
  rcases role with plain | ⟨w, member, has⟩
  · simp only [SiteCode.rowAt, absent, plain, SiteCode.plainRow, body, phase, site,
      beq_self_eq_true, Bool.true_and, ↓reduceIte, SourcePt.inside]
    rw [ordinaryHeader f pt act pi info]
    refine ⟨_, _, rfl, ?_, .inl (fun _ _ _ => ⟨none, rfl⟩)⟩
    simp [SourcePt.refs, plain]
  · have markedBody : code.marking.base.source.fn? pt.fn = some f := body
    have markedSite : code.marking.isLoop pt.fn pt.pos = true := site
    have row : code.rowAt pt act = w.row act (loopHeaderRow f {pt with caller := none} act) := by
      simp [SiteCode.rowAt, absent, member, has, phase, memberReturnPhase, SiteCode.plainRow,
        markedBody, markedSite]
    rw [row, ordinaryHeader f {pt with caller := none} act pi info, nestedHeader]
    have place (x : String) : w.place act (Place.binding act x) = Place.binding (w.home act x) x := by
      simp [MemberAt.place, Place.binding]
    simp only [SourcePt.inside, member, place]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · by_cases inside : w.region.isPrefixOf pt.pos = true <;> simp [MemberAt.next, inside, SourcePt.refs]
    · by_cases inside : w.region.isPrefixOf pt.pos = true
      · exact .inl (fun _ _ _ => ⟨some w, by simp [MemberAt.next, inside]⟩)
      · exact .inr (fun _ _ _ => by simp [MemberAt.next, inside, SourcePt.refs])

theorem headerLocations {code : SiteCode} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}
    (act : ActId) (absent : code.siteAt pt = none)
    (role : pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧ code.hasMember w = true)
    (body : code.base.source.fn? pt.fn = some f) (phase : pt.phase = 2)
    (site : code.isLoop pt.fn pt.pos = true) (info : posInfo f pt.pos = some pi) :
    let home := homeIn pt.inside act
    let binder := loopBinder pi.stmt pt.pos
    let upper := hiddenName "upper" pt.pos
    ∃ next leave, code.rowAt pt act = headerReads (Place.binding (home binder) binder)
      (Place.binding (home upper) upper) home (usedRefs f [pt.pos]) next leave := by
  obtain ⟨next, leave, shape, _⟩ := headerRoutes act absent role body phase site info
  exact ⟨next, leave, shape⟩

private theorem cutRead {r : StrandReach} {s : Store} {start : Row SourcePt}
    {p : Place} {k : Held → Row SourcePt} {before after : List RowEvent} {dest : SourcePt}
    (cut : RowPrefix r start s (.read p k) s before)
    (ran : execRow r (.read p k) s before = .ok s after (.goto dest)) :
    ∃ v events, s.get? (p.redirectBy r.redirect) = some v ∧
      RowPrefix r start s (k v) s events ∧
      execRow r (k v) s events = .ok s after (.goto dest) := by
  rw [execRow] at ran
  split at ran
  · rename_i v allowed got
    exact ⟨v, _, got, .step cut (.read rfl allowed got), ran⟩
  · cases ran

/-- Keep the two actual reads in the prefix of the preparation. This
also distinguishes a launch with no saved names from leaving the loop. -/
theorem headerCut {r : StrandReach} {s : Store} {after : List RowEvent}
    {lower upper : Place} {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave dest : SourcePt}
    {row : Row SourcePt}
    (shape : row = headerReads lower upper home names next leave)
    (ran : execRow r row s [] = .ok s after (.goto dest)) (launch : leave ≠ dest) :
    ∃ lo hi events, s.get? (lower.redirectBy r.redirect) = some (.owned (.int 64 false lo)) ∧
      s.get? (upper.redirectBy r.redirect) = some (.owned (.int 64 false hi)) ∧ lo < hi ∧
      RowPrefix r row s (readRefs home names [] fun vs => .finish (.goto (next lo hi vs))) s events ∧
      execRow r (readRefs home names [] fun vs => .finish (.goto (next lo hi vs))) s events =
        .ok s after (.goto dest) := by
  subst row
  unfold headerReads at ran ⊢
  obtain ⟨i, _, low, first, tail⟩ := cutRead .entry ran
  obtain ⟨u, _, high, second, done⟩ := cutRead first tail
  split at done
  · rename_i lo hi
    split at done
    · rename_i lt
      refine ⟨lo, hi, _, low, high, lt, ?_, done⟩
      simpa only [ite_eq_left lt] using second
    · rw [execRow] at done
      cases done
      exact absurd rfl launch
  · cases done

/-- The same earlier turn supplies the two physical endpoint reads,
the range, and the holder of every reference that made it into the
launch. The later strand can still be waiting to take its first step. -/
theorem headerToMember {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {parent st : Strand SourcePt} {f g : Frame SourcePt} {fs : List (Frame SourcePt)}
    {lower upper : Place} {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt} {after : List RowEvent}
    (run : RunTo code env ms n) (earlier : n < j)
    (lookup : (ms n).strand? st.id = some parent) (stack : parent.frames = f :: fs)
    (step : stepBy code env (ms n) st.id = some (ms (n+1)))
    (kept : ∀ l, n < l → l < j → (ms l).strand? st.id = some st)
    (shape : Code.rowAt code f.point f.act = headerReads lower upper home names next leave)
    (ran : execRow parent.reach (Code.rowAt code f.point f.act) (ms n).store [] =
      .ok (ms n).store after (.goto g.point)) (launch : leave ≠ g.point)
    (saves : ∀ lo hi vs, ∃ inside, (next lo hi vs).caller = some (.launch (some (lo,hi)) vs inside))
    (homes : ∀ z, home z = homeIn f.point.inside g.act z) :
    ∃ lo hi vs inside,
      (ms n).store.get? (parent.reached lower) = some (.owned (.int 64 false lo)) ∧
      (ms n).store.get? (parent.reached upper) = some (.owned (.int 64 false hi)) ∧ lo < hi ∧
      g.point.caller = some (.launch (some (lo,hi)) vs inside) ∧ vs.map Prod.fst = names ∧
      (∀ x v, (x,v) ∈ vs →
        (ms n).store.get? (parent.reached (Place.binding (home x) x)) = some v) ∧
      Preparation code env ms j st g ∧
      ∀ x v, (x,v) ∈ g.point.refs → ∃ act name z,
        parent.reached (Place.binding (home x) x) = Place.binding act name ∧
        ReadAt code env ms j st g x v n (.binding act name) ∧
        (ms n).store.root? (.binding act name) = some v ∧ v.sel? = some z := by
  obtain ⟨lo, hi, events, low, high, lt, cut, done⟩ := headerCut shape ran launch
  obtain ⟨vs, dest, keys, reads⟩ := prepared done
  rw [List.nil_append] at dest
  obtain ⟨inside, caller⟩ := saves lo hi vs
  refine ⟨lo, hi, vs, inside, low, high, lt, dest ▸ caller, keys, reads, ?_⟩
  suffices saved : ∀ x v, (x,v) ∈ g.point.refs → ∃ act name z,
      parent.reached (Place.binding (home x) x) = Place.binding act name ∧
      ReadAt code env ms j st g x v n (.binding act name) ∧
      (ms n).store.root? (.binding act name) = some v ∧ v.sel? = some z by
    refine ⟨?_, saved⟩
    intro x v mem
    obtain ⟨a, y, _, _, read, _⟩ := saved x v mem
    exact ⟨n, .binding a y, read⟩
  intro x v mem
  obtain ⟨act, name, whole⟩ := reachedWholeBinding (run.started (Nat.le_refl n)) lookup (home x) x
  have read : ReadAt code env ms j st g x v n (.binding act name) :=
    ⟨parent, f, fs, home, names, events, after, next lo hi, earlier, lookup, step, kept, stack,
      homes, cut, done, fun args => ⟨some (lo,hi), saves lo hi args⟩, whole, mem⟩
  obtain ⟨get, _, ref⟩ := read.lookup
  have selected : ∃ z, v.sel? = some z := by
    cases v with
    | owned _ => cases ref
    | ref p _ => exact ⟨.one p, rfl⟩
    | range b es _ => exact ⟨.elems b es, rfl⟩
  obtain ⟨z, sel⟩ := selected
  exact ⟨act, name, z, whole, read, get, sel⟩

/-- Connect the read on the header edge to the actual indexed member
on the later launch edge. In particular, the new record includes the
same range base even when its list of targets is empty. -/
theorem headerInstalled {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {parent st : Strand SourcePt} {f g : Frame SourcePt} {fs : List (Frame SourcePt)}
    {lower upper : Place} {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt} {after : List RowEvent}
    {es : Entries} {cs : List Cell} {q entry : SourcePt} {callers : List (Frame SourcePt)}
    {index : Nat} {args prior rest : List (String × Held)} {x : String} {v : Held}
    (run : RunTo code env ms j) (earlier : n < j)
    (lookup : (ms n).strand? st.id = some parent) (stack : parent.frames = f :: fs)
    (step : stepBy code env (ms n) st.id = some (ms (n+1)))
    (kept : ∀ l, n < l → l < j → (ms l).strand? st.id = some st)
    (shape : Code.rowAt code f.point f.act = headerReads lower upper home names next leave)
    (ran : execRow parent.reach (Code.rowAt code f.point f.act) (ms n).store [] =
      .ok (ms n).store after (.goto g.point)) (launch : leave ≠ g.point)
    (saves : ∀ lo hi vs, ∃ inside, (next lo hi vs).caller = some (.launch (some (lo,hi)) vs inside))
    (homes : ∀ z, home z = homeIn f.point.inside g.act z)
    (running : Launch.Running code env (ms j) st g callers (ms j).store [] (.overlap es cs q))
    (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
    (install : stepBy code env (ms j) st.id = some (ms (j+1)))
    (member : es[index]? = some (entry, args ++ g.point.refs))
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst) :
    let dest : ActId := (g.origin ++ [((ms j).counts g.origin).started + index], 0)
    ∃ act name z d,
      parent.reached (Place.binding (home x) x) = Place.binding act name ∧
      ReadAt code env ms j st g x v n (.binding act name) ∧
      (ms n).store.root? (.binding act name) = some v ∧ v.sel? = some z ∧
      (ms (j+1)).store.root? (.binding dest x) = some v ∧
      (ms j).trace.size ≤ d ∧
      lastBind (ms (j+1)).trace (.binding dest x) = some (d,z.places,v.support) := by
  have mem : (x,v) ∈ g.point.refs := by
    rw [saved]
    exact List.mem_append.mpr (.inr List.mem_cons_self)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, reads⟩ :=
    headerToMember (run.before (Nat.le_of_lt earlier)) earlier lookup stack step kept shape ran launch saves homes
  obtain ⟨act, name, z, place, read, get, sel⟩ := reads x v mem
  obtain ⟨installed, d, fresh, born⟩ := orderedInstalled (ms := ms) (j := j)
    running choice install (run.started (Nat.le_refl j)) member saved last (RowFormedStep.held_parts sel).1
  exact ⟨act, name, z, d, place, read, get, sel, installed, fresh, born⟩

#print axioms headerInstalled
#print axioms headerLocations
#print axioms headerCut
#print axioms headerToMember

private theorem countsOfSaved {code : Started SiteCode} {g : Frame SourcePt}
    {es : Entries} {site : SourceSite}
    (made : site.Launches code.code.base.params code.code.base.source g.point g.act es)
    (saved : ∀ arg ∈ g.point.refs, arg.2.counted) :
    ∀ e ∈ es, ∀ arg ∈ e.2, arg.2.counted := by
  have inputs : ∀ w : MemberAt, ∀ arg ∈ w.inputs ++ g.point.refs, arg.2.counted := by
    intro w arg mem
    rcases List.mem_append.mp mem with given | ref
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp given
      trivial
    · exact saved _ ref
  obtain ⟨f, _, launch⟩ := made
  intro e listed
  cases form : site.form with
  | run =>
    rw [form] at launch
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp listed
    obtain ⟨p, _, member⟩ := mappedAt launch i lt
    unfold siteMember at member
    repeat' split at member
    all_goals first | (cases member; done) | (injection member with eq; rw [← eq])
    · intro arg mem
      rcases List.mem_append.mp mem with given | ref
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp given
        trivial
      · exact saved _ ref
    · exact inputs _
  | loop | certified =>
    rw [form] at launch
    obtain ⟨pi, _, each⟩ := launch
    obtain ⟨v, args⟩ := each e listed
    rw [args]
    intro arg mem
    rcases List.mem_cons.mp mem with rfl | rest
    · trivial
    · exact inputs _ arg rest

theorem launchArgumentCounts {code : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    {es : Entries} {site : SourceSite}
    (made : site.Launches code.code.base.params code.code.base.source g.point g.act es)
    (prep : Preparation code env ms j st g)
    (bounds : ∀ i < j, DescribeProof.StoreCounts (ms i).store) :
    ∀ e ∈ es, ∀ arg ∈ e.2, arg.2.counted := by
  have saved : ∀ arg ∈ g.point.refs, arg.2.counted := by
    rintro ⟨x, v⟩ mem
    obtain ⟨n, r, read, got, _⟩ := prep.lookup mem
    obtain ⟨_, _, _, _, _, _, _, _, lt, _⟩ := read
    exact bounds n lt ⟨r, []⟩ v got
  exact countsOfSaved (code := code) (g := g) made saved

/-- A saved selection has a physical source earlier on this same run.
Use the earlier redirect and read the range base even for an empty view. -/
theorem savedAtLaunch {code : Started SiteCode} {env : Env} {ty : SourceTyping}
    {ms : Nat → Machine SourcePt} {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms j)
    (active : RunningFrame code env (ms j) st.id st g)
    {x : String} {v : Held} (mem : (x,v) ∈ g.point.refs) :
    ∃ i < j, ∃ s parent f z, RunningFrame code env (ms i) s parent f ∧ f.act = g.act ∧
      (ms i).store.get? ((Place.binding (homeIn g.point.inside g.act x) x).redirectBy parent.redirect) =
        some v ∧ v.sel? = some z := by
  obtain ⟨_, i, lt, s, parent, f, frame, act, got⟩ :=
    CallProof.HandBackCaptures.captured inputs run active x v mem
  have ref : v.targets.isSome = true := by
    unfold SourcePt.refs at mem
    split at mem
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1).1
    · cases mem
  cases v with
  | owned => cases ref
  | ref p _ => exact ⟨i, lt, s, parent, f, .one p, frame, act, got, rfl⟩
  | range b es _ => exact ⟨i, lt, s, parent, f, .elems b es, frame, act, got, rfl⟩

#print axioms savedAtLaunch

theorem launchCountsFromRun {code : Started SiteCode} {env : Env} {ty : SourceTyping}
    {ms : Nat → Machine SourcePt} {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    {es : Entries} {site : SourceSite}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms j)
    (active : RunningFrame code env (ms j) st.id st g)
    (made : site.Launches code.code.base.params code.code.base.source g.point g.act es)
    (bounds : ∀ i < j, DescribeProof.StoreCounts (ms i).store) :
    ∀ e ∈ es, ∀ arg ∈ e.2, arg.2.counted := by
  apply countsOfSaved (code := code) (g := g) made
  rintro ⟨x, v⟩ mem
  obtain ⟨i, lt, _, _, _, _, _, _, got, _⟩ := savedAtLaunch inputs run active mem
  exact bounds i lt _ v got

#print axioms launchCountsFromRun

private theorem boundArgumentsCount (act : ActId) (args : List (String × Held))
    (allArgs : ∀ arg ∈ args, arg.2.counted) :
    DescribeProof.StoreCounts (bindArgs {} act args) := by
  suffices fold : ∀ s : Store, DescribeProof.StoreCounts s →
      DescribeProof.StoreCounts (args.foldl (fun t arg => t.setRoot (.binding act arg.1) (some arg.2)) s) by
    apply fold
    apply DescribeProof.StoreCounts.of_roots
    intro r h got
    change none = some h at got
    cases got
  induction args with
  | nil => exact fun _ h => h
  | cons arg rest ih =>
    intro s counts
    apply ih (fun a mem => allArgs a (List.mem_cons_of_mem _ mem))
    apply DescribeProof.StoreCounts.setRoot counts
    intro h eq
    rw [← Option.some.inj eq]
    exact allArgs arg List.mem_cons_self

/-- A launch only installs ranges already read during preparation. Other
strands may have changed the bindings between preparation and launch. -/
theorem orderedLaunchCounts {code : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    {es : Entries} {fs : List (Frame SourcePt)} {cs : List Cell} {q : SourcePt}
    (run : RunTo code env ms j)
    (running : Launch.Running code env (ms j) st g fs (ms j).store [] (.overlap es cs q))
    (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
    (step : stepBy code env (ms j) st.id = some (ms (j+1)))
    (prep : Preparation code env ms j st g)
    (bounds : ∀ i ≤ j, DescribeProof.StoreCounts (ms i).store) :
    DescribeProof.StoreCounts (ms (j+1)).store := by
  obtain ⟨_, _, made, _, _⟩ := SiteCode.launch_row (c := code.code) running.row
  have args := launchArgumentCounts made prep (fun i lt => bounds i (Nat.le_of_lt lt))
  have batch := (Launch.orderedLaunch (Launch.reachedValid (run.started (Nat.le_refl j))) running choice step).1
  apply DescribeProof.StoreCounts.of_roots
  intro root h got
  by_cases new : ∃ i, i < es.length ∧ ∃ x, root = Root.binding
      (g.origin ++ [((ms j).counts g.origin).started + i], 0) x
  · obtain ⟨i, lt, x, rfl⟩ := new
    rw [batch.argsAll i es[i] (List.getElem?_eq_getElem lt) x (by simp)] at got
    exact boundArgumentsCount _ _ (args es[i] (List.getElem_mem lt)) ⟨_, []⟩ h got
  · let p : Place := ⟨root, []⟩
    have same := batch.agrees p (fun i lt x eq => new ⟨i, lt, x, eq⟩)
    apply bounds j (Nat.le_refl j) p h
    rw [same.2 p (by simp [Place.covers, p])]
    exact got

#print axioms orderedLaunchCounts

theorem noHeaderLaunch {code : SiteCode} {pt : SourcePt}
    (role : pt.caller = none ∨ ∃ w, pt.caller = some (.member w) ∧ code.hasMember w = true)
    (phase : pt.phase = 2) : code.siteAt pt = none := by
  apply List.find?_eq_none.mpr
  intro site _
  rcases role with plain | ⟨w, member, _⟩
  · cases site.form <;> simp [plain, phase]
  · cases site.form <;> simp [member, phase]

/-- The source of a saved launch is the last turn of this strand.
The schedule may include turns of other strands before installation. -/
def SavedFrom (code : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (j : Nat) (st : Strand SourcePt) : Prop :=
  ∃ n parent f fs after dest, n < j ∧
    Launch.Running code env (ms n) parent f fs (ms n).store after (.goto dest) ∧
    parent.id = st.id ∧ stepBy code env (ms n) parent.id = some (ms (n+1)) ∧
    (∀ l, n < l → l < j → ∃ src, src ≠ .strand parent.id ∧
      stepAt code env (ms l) src = some (ms (l+1))) ∧
    ((∃ names, code.code.preparationNames f.point = some names) ∨
      ∃ fn pi, (f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧
        code.code.hasMember w = true) ∧ code.code.base.source.fn? f.point.fn = some fn ∧
        f.point.phase = 2 ∧ code.code.isLoop f.point.fn f.point.pos = true ∧
        posInfo fn f.point.pos = some pi)

/-- Resolve every saved reference at the earlier row, including the
ordinary preparation whose reads begin at event zero. -/
theorem SavedFrom.preparation {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {callers : List (Frame SourcePt)}
    {es : Entries} {cs : List Cell} {q : SourcePt}
    (source : SavedFrom code env ms j st) (run : RunTo code env ms j)
    (running : Launch.Running code env (ms j) st g callers (ms j).store [] (.overlap es cs q)) :
    Preparation code env ms j st g := by
  obtain ⟨n, parent, f, fs, after, dest, earlier, header, same, step, others, origin⟩ := source
  by_cases empty : g.point.refs = []
  · intro x v mem
    simp [empty] at mem
  have stays := gotoPreserved (run.started (Nat.le_of_lt earlier)) header.lookup header.empty
    header.mode header.frames header.row step others
  have lookup := header.lookup
  rw [same] at stays lookup step
  have eq := Option.some.inj (running.lookup.symm.trans (stays j earlier (Nat.le_refl j)))
  have kept : ∀ l, n < l → l < j → (ms l).strand? st.id = some st := by
    intro l above below
    exact (stays l above (Nat.le_of_lt below)).trans (congrArg some eq.symm)
  have top : { f with point := dest } :: fs = g :: callers :=
    (congrArg Strand.frames eq).symm.trans running.frames
  have target : dest = g.point := congrArg Frame.point (List.cons.inj top).1
  have acts : f.act = g.act := (congrArg Frame.act (List.cons.inj top).1 :)
  have homes : ∀ z, homeIn f.point.inside f.act z = homeIn f.point.inside g.act z := fun z => by rw [acts]
  have ran := header.row
  rw [target] at ran
  rcases origin with ⟨names, prep⟩ | ⟨fn, pi, role, body, phase, site, info⟩
  · let home := homeIn f.point.inside f.act
    let next : List (String × Held) → SourcePt := fun refs =>
      { f.point with caller := some (.launch none refs f.point.inside) }
    have shape : Code.rowAt code f.point f.act =
        readRefs home names [] (fun refs => .finish (.goto (next refs))) :=
      DescribeProof.preparation_row prep f.act
    rw [shape] at ran
    intro x v mem
    obtain ⟨act, name, whole⟩ := reachedWholeBinding (run.started (Nat.le_of_lt earlier))
      lookup (home x) x
    refine ⟨n, .binding act name, parent, f, fs, home, names, [], after, next, earlier,
      lookup, step, kept, header.frames, homes, ?_, ran, fun refs => ⟨none, f.point.inside, rfl⟩, whole, mem⟩
    rw [shape]
    exact .entry
  obtain ⟨next, leave, shape, exit, routes⟩ :=
    headerRoutes f.act (noHeaderLaunch role phase) role body phase site info
  have launch : leave ≠ g.point := fun eq => empty (eq ▸ exit)
  rcases routes with saves | outside
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, prep, _⟩ :=
      headerToMember (run.before (Nat.le_of_lt earlier)) earlier lookup header.frames step kept shape ran launch saves
        homes
    exact prep
  · obtain ⟨lo, hi, _, _, _, _, _, done⟩ := headerCut shape ran launch
    obtain ⟨vs, dest, _⟩ := prepared done
    rw [List.nil_append] at dest
    exact absurd (dest.symm ▸ outside lo hi vs : g.point.refs = []) empty

#print axioms SavedFrom.preparation

/-- At the ordered installation after a counted header, recover preparation
from the actual earlier row, even for a member inside another loop. -/
theorem headerLaunchCounts {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {n j : Nat} {parent st : Strand SourcePt} {f g : Frame SourcePt} {fs callers : List (Frame SourcePt)}
    {fn : SourceFn} {pi : PosInfo} {after : List RowEvent} {es : Entries} {cs : List Cell} {q : SourcePt}
    (run : RunTo code env ms j) (earlier : n < j)
    {dest : SourcePt}
    (header : Launch.Running code env (ms n) parent f fs (ms n).store after (.goto dest))
    (same : parent.id = st.id)
    (step : stepBy code env (ms n) parent.id = some (ms (n+1)))
    (others : ∀ l, n < l → l < j → ∃ src, src ≠ .strand parent.id ∧
      stepAt code env (ms l) src = some (ms (l+1)))
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ code.code.hasMember w = true)
    (body : code.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (site : code.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (running : Launch.Running code env (ms j) st g callers (ms j).store [] (.overlap es cs q))
    (choice : env.overlap g.origin ((ms j).counts g.origin).sites = false)
    (install : stepBy code env (ms j) st.id = some (ms (j+1)))
    (bounds : ∀ i ≤ j, DescribeProof.StoreCounts (ms i).store) :
    DescribeProof.StoreCounts (ms (j+1)).store := by
  refine orderedLaunchCounts run running choice install ?_ bounds
  exact SavedFrom.preparation ⟨n, parent, f, fs, after, dest, earlier, header, same, step, others,
    .inr ⟨fn, pi, role, body, phase, site, info⟩⟩ run running

#print axioms headerLaunchCounts

end Kernel.MemberEntry
