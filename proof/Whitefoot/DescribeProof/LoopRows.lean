module

public import Whitefoot.DescribeProof.MemberFrames
public import Whitefoot.OwnProofs.Store

/-! The ordered loop's physical rows. The two intermediate points have no
source arrival. A saved range, in contrast, still stands at the test. -/

@[expose] public section


namespace Kernel.DescribeProof.Loop

variable {w : MemberAt} {own : ActId} {r : StrandReach} {t u : Store}
  {acc evs : List RowEvent} {ctl : Control SourcePt}

private theorem readTrace {p : Place} {k : Held → Row SourcePt}
    (h : execRow r (.read p k) t acc = .ok u evs ctl) :
    ∃ v more, t.get? (p.redirectBy r.redirect) = some v ∧
      more = acc ++ [.access { kind := .read, place := p.redirectBy r.redirect } none] ∧
      execRow r (k v) t more = .ok u evs ctl := by
  simp only [execRow] at h
  split at h
  · rename_i v _ get
    exact ⟨v, _, get, rfl, h⟩
  · cases h

theorem read_ok {p : Place} {k : Held → Row SourcePt}
    (h : execRow r (.read p k) t acc = .ok u evs ctl) :
    ∃ v more, t.get? (p.redirectBy r.redirect) = some v ∧ execRow r (k v) t more = .ok u evs ctl := by
  obtain ⟨v, more, get, _, next⟩ := readTrace h
  exact ⟨v, more, get, next⟩

private theorem write_ok {a : ActId} {n : String} {v : Held} {next : Row SourcePt}
    (plain : r.redirect = [])
    (h : execRow r (.write (Place.binding a n) v next) t acc = .ok u evs ctl) :
    ∃ more, more = acc ++ RowEvent.ofWrite { kind := .write, place := Place.binding a n }
      (Place.binding a n) v ∧ execRow r next (t.setRoot (.binding a n) (some v)) more = .ok u evs ctl := by
  simp only [execRow, plain] at h
  split at h
  · rename_i store _ put
    change some (t.setRoot (.binding a n) (some v)) = some store at put
    cases put
    exact ⟨_, rfl, h⟩
  · cases h

abbrev departing := HandBack.departing

/-- In order, read each private binding and either leave its owner alone or
replace the owner's binding. Later reads see the preceding writes. -/
inductive Handed (w : MemberAt) (own : ActId) : List String → Store → Store → Prop
  | done (t : Store) : Handed w own [] t t
  | skip {n : String} {ns : List String} {t u : Store} {v : Held} : t.get? (Place.binding own n) = some v → departing own v = true →
      Handed w own ns t u → Handed w own (n :: ns) t u
  | put {n : String} {ns : List String} {t u : Store} {v : Held} : t.get? (Place.binding own n) = some v → departing own v = false →
      Handed w own ns (t.setRoot (.binding (w.owner own n) n) (some v)) u → Handed w own (n :: ns) t u

theorem Handed.keeps {ns : List String} (h : Handed w own ns t u) (x : Root)
    (other : ∀ n ∈ ns, x ≠ .binding (w.owner own n) n) : u.root? x = t.root? x := by
  induction h with
  | done => rfl
  | skip _ _ _ ih => exact ih (fun n hn => other n (List.mem_cons_of_mem _ hn))
  | put _ _ _ ih =>
    rw [ih (fun n hn => other n (List.mem_cons_of_mem _ hn))]
    exact Store.root?_setRoot_other _ _ (other _ List.mem_cons_self)

/-- The events for one requested hand-back, read from the private
slot before any writes. A departing target is read but not copied. -/
def handEvents (w : MemberAt) (a : ActId) (s : Store) (n : String) : List RowEvent :=
  let read := RowEvent.access { kind := .read, place := Place.binding a n } none
  let dst := Place.binding (w.owner a n) n
  match s.root? (.binding a n) with
  | none => []
  | some v => if departing a v then [read]
    else read :: RowEvent.ofWrite { kind := .write, place := dst } dst v

/-- A write to the same private slot would write exactly the value
just read. In particular repeated names use the same pre-row value. -/
private theorem privateSlots {a : ActId} {n : String} {v : Held}
    (get : t.root? (.binding own n) = some v) (x : String) :
    (t.setRoot (.binding a n) (some v)).root? (.binding own x) =
      t.root? (.binding own x) := by
  by_cases eq : Root.binding own x = .binding a n
  · obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
    exact (Store.root?_setRoot_self _ _ _).trans get.symm
  · exact Store.root?_setRoot_other _ _ eq

theorem handBackTrace (plain : r.redirect = [])
    (h : execRow r (w.handBack own) t acc = .ok u evs ctl) :
    let names := w.bound.filter fun n => (Place.binding own n).outsideCopies
    ctl = .ret [] ∧ Handed w own names t u ∧ evs = acc ++ names.flatMap (handEvents w own t) := by
  suffices ∀ ns (s : Store) before, (∀ x, s.root? (.binding own x) = t.root? (.binding own x)) →
      execRow r (Row.handBackEach own (w.owner own) ns) s before = .ok u evs ctl →
      ctl = .ret [] ∧ Handed w own ns s u ∧ evs = before ++ ns.flatMap (handEvents w own t)
    from this _ t acc (fun _ => rfl) h
  intro ns
  induction ns with
  | nil =>
    intro s before _ run
    simp only [Row.handBackEach, execRow] at run
    cases run
    exact ⟨rfl, .done _, by simp⟩
  | cons n ns ih =>
    intro s before same run
    rw [Row.handBackEach] at run
    obtain ⟨v, more, get, added, row⟩ := readTrace run
    rw [plain] at get added
    change s.root? (.binding own n) = some v at get
    have initial := (same n).symm.trans get
    split at row
    · rename_i skip
      change departing own v = true at skip
      obtain ⟨ret, rest, events⟩ := ih _ _ same row
      refine ⟨ret, .skip get skip rest, ?_⟩
      rw [events, added, List.flatMap_cons, List.append_assoc]
      simp [handEvents, initial, skip, Place.redirectBy]
    · rename_i put
      have keep : departing own v = false := Bool.eq_false_iff.mpr put
      obtain ⟨_, written, next⟩ := write_ok plain row
      obtain ⟨ret, rest, events⟩ := ih _ _ (fun x => (privateSlots get x).trans (same x)) next
      refine ⟨ret, .put get keep rest, ?_⟩
      rw [events, written, added, List.flatMap_cons]
      simp [handEvents, initial, keep, Place.redirectBy]

/-- This characterization includes a rebind to the very same value.
The event records both the selected targets and their support. -/
theorem handBinding {root : Root} {ts : List Place} {support : RefSupport}
    (plain : r.redirect = []) (h : execRow r (w.handBack own) t [] = .ok u evs ctl) :
    RowEvent.refBind root ts support ∈ evs ↔
    ∃ n ∈ w.bound, (Place.binding own n).outsideCopies = true ∧
      ∃ v, t.root? (.binding own n) = some v ∧ departing own v = false ∧
      root = .binding (w.owner own n) n ∧ v.targets = some ts ∧ v.support = support := by
  obtain ⟨_, _, events⟩ := handBackTrace plain h
  rw [events, List.nil_append, List.mem_flatMap]
  constructor
  · rintro ⟨n, mem, hit⟩
    obtain ⟨bound, outside⟩ := List.mem_filter.mp mem
    refine ⟨n, bound, outside, ?_⟩
    unfold handEvents at hit
    cases get : t.root? (.binding own n) with
    | none => simp [get] at hit
    | some v =>
      refine ⟨v, rfl, ?_⟩
      cases keep : departing own v with
      | true => simp [get, keep] at hit
      | false =>
        cases targets : v.targets <;> simp [get, keep, targets, RowEvent.ofWrite, Place.binding] at hit
        obtain ⟨rfl, rfl, rfl⟩ := hit
        exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨n, bound, outside, v, get, keep, rfl, targets, rfl⟩
    exact ⟨n, List.mem_filter.mpr ⟨bound, outside⟩, by
      simp [handEvents, get, keep, targets, RowEvent.ofWrite, Place.binding]⟩

theorem handBack (plain : r.redirect = [])
    (h : execRow r (w.handBack own) t acc = .ok u evs ctl) :
    ctl = .ret [] ∧ Handed w own (w.bound.filter fun n => (Place.binding own n).outsideCopies) t u := by
  obtain ⟨ret, writes, _⟩ := handBackTrace plain h
  exact ⟨ret, writes⟩

theorem handedOfSteps {ns : List String}
    (steps : HandBack.Steps own (w.owner own) r ns t acc u evs) : Handed w own ns t u := by
  induction steps with
  | done => exact .done _
  | skip _ get skip _ ih => exact .skip get skip ih
  | put _ get keep _ _ ih => exact .put get keep ih

/-- A member end cannot be a launch. Its own source point determines
the complete row, including continuations for values not read in this run. -/
theorem returnRow {c : SiteCode} {pt : SourcePt} (role : pt.caller = some (.member w))
    (placed : c.hasMember w = true) (phase : pt.phase = memberReturnPhase) (a : ActId) :
    Code.rowAt c pt a = Row.handBackEach a (w.owner a)
      (w.bound.filter fun n => (Place.binding a n).outsideCopies) := by
  have site : c.siteAt pt = none := by
    unfold SiteCode.siteAt
    apply List.find?_eq_none.mpr
    intro s _
    cases s.form <;> simp [role, phase, memberReturnPhase]
  change c.rowAt pt a = _
  simp only [SiteCode.rowAt, site, role, placed, phase, beq_self_eq_true, ↓reduceIte, MemberAt.handBack]

theorem returnedSteps {c : SiteCode} {pt : SourcePt} (role : pt.caller = some (.member w))
    (placed : c.hasMember w = true) (phase : pt.phase = memberReturnPhase) (plain : r.redirect = [])
    (run : execRow r (Code.rowAt c pt own) t acc = .ok u evs ctl) :
    ctl = .ret [] ∧ HandBack.Steps own (w.owner own) r
      (w.bound.filter fun n => (Place.binding own n).outsideCopies) t acc u evs := by
  rw [returnRow role placed phase] at run
  exact HandBack.stepsOfRun plain run

private theorem bindingExists (s : Store) (a : ActId) (n : String) :
    s.placeExists (.binding a n) = s.acts.contains a := by
  simp [Store.placeExists, Place.binding, Store.rootExists]

/-- The store on entry suffices. No hypothesis about successful execution
or about any later store is needed. An enclosing owner cannot overwrite a
private copy needed for a subsequent read. -/
theorem copiesReady {ns : List String} (live : t.acts.contains own = true)
    (owners : ∀ n ∈ ns, w.owner own n ≠ own ∧ t.acts.contains (w.owner own n) = true)
    (copies : ∀ n ∈ ns, ∃ v, t.root? (.binding own n) = some v)
    (reach : StrandReach) (prior : List RowEvent) :
    ∃ last events, HandBack.Steps own (w.owner own) reach ns t prior last events := by
  induction ns generalizing t prior with
  | nil => exact ⟨_, _, .done _ _⟩
  | cons n ns ih =>
    obtain ⟨other, active⟩ := owners n List.mem_cons_self
    obtain ⟨v, got⟩ := copies n List.mem_cons_self
    have get : t.get? (.binding own n) = some v := got
    have read : (HandBack.read own n).defined t reach.holding = true := by
      simp only [HandBack.read, Access.defined, bindingExists, live, Store.holds, get]
      rfl
    have rest := fun x (hx : x ∈ ns) => owners x (List.mem_cons_of_mem _ hx)
    let more := prior ++ [RowEvent.access (HandBack.read own n) none]
    cases skip : HandBack.departing own v with
    | true =>
      obtain ⟨_, _, steps⟩ := ih (prior := more) live rest (fun x hx => copies x (List.mem_cons_of_mem _ hx))
      exact ⟨_, _, .skip read get skip steps⟩
    | false =>
      have write : (HandBack.write (w.owner own n) n).defined t reach.writeHolding = true := by
        simp only [HandBack.write, Access.defined, bindingExists, active]
        rfl
      let next := t.setRoot (.binding (w.owner own n) n) (some v)
      have kept : ∀ x ∈ ns, ∃ h, next.root? (.binding own x) = some h := by
        intro x hx
        have ne : Root.binding own x ≠ .binding (w.owner own n) n :=
          fun eq => other (Root.binding.inj eq).1.symm
        unfold next
        rw [Store.root?_setRoot_other _ _ ne]
        exact copies x (List.mem_cons_of_mem _ hx)
      obtain ⟨_, _, steps⟩ := ih (t := next) (prior := more ++
        RowEvent.ofWrite (HandBack.write (w.owner own n) n) (Place.binding (w.owner own n) n) v) live rest kept
      exact ⟨_, _, .put read get skip write steps⟩

theorem returnReady {c : SiteCode} {pt : SourcePt} (role : pt.caller = some (.member w))
    (placed : c.hasMember w = true) (phase : pt.phase = memberReturnPhase) (plain : r.redirect = [])
    (live : t.acts.contains own = true)
    (owners : ∀ n ∈ w.bound, w.owner own n ≠ own ∧ t.acts.contains (w.owner own n) = true)
    (copies : ∀ n ∈ w.bound, ∃ v, t.root? (.binding own n) = some v) :
    ∃ last events, execRow r (Code.rowAt c pt own) t acc = .ok last events (.ret []) ∧
      ∀ x : Root, (∀ n ∈ w.bound, x ≠ .binding (w.owner own n) n) → last.root? x = t.root? x := by
  rw [returnRow role placed phase]
  obtain ⟨last, events, steps⟩ := copiesReady (w := w)
    (ns := w.bound.filter fun n => (Place.binding own n).outsideCopies) live
    (fun n hn => owners n (List.mem_filter.mp hn).1) (fun n hn => copies n (List.mem_filter.mp hn).1) r acc
  exact ⟨last, events, steps.run plain, fun x hx =>
    (handedOfSteps steps).keeps x fun n hn => hx n (List.mem_filter.mp hn).1⟩

theorem outer_owner {inside : Option MemberAt} {a : ActId} {names : List String} {n : String}
    (outer : w.outer = outerNames inside a names) (mem : n ∈ names) :
    w.owner own n = homeIn inside a n := by
  unfold MemberAt.owner
  rw [outer]
  clear outer
  induction names with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [outerNames, List.map_cons, List.lookup_cons]
    by_cases eq : n = x
    · subst x
      simp [homeIn]
    · rw [beq_eq_false_iff_ne.mpr eq]
      exact ih (by simpa [eq] using mem)

/-- The final destination reflects the member's value even if the name
occurs more than once. A skipped transfer preserves absence as well. -/
theorem Handed.transfer {ns : List String} (h : Handed w own ns t u)
    {x : String} (mem : x ∈ ns) :
    ∃ v, t.root? (.binding own x) = some v ∧
      u.root? (.binding (w.owner own x) x) =
        if departing own v then t.root? (.binding (w.owner own x) x) else some v := by
  induction h with
  | done => simp at mem
  | @skip n ns s _ v get leaves rest ih =>
    by_cases later : x ∈ ns
    · exact ih later
    have eq : x = n := (List.mem_cons.mp mem).resolve_right later
    subst n
    refine ⟨v, get, ?_⟩
    rw [ite_eq_left leaves]
    exact rest.keeps _ (by intro y hy e; exact later ((Root.binding.inj e).2 ▸ hy))
  | @put n ns s _ v get stays rest ih =>
    by_cases eq : x = n
    · subst n
      refine ⟨v, get, ?_⟩
      rw [ite_eq_right (by simp [stays])]
      by_cases later : x ∈ ns
      · obtain ⟨z, found, result⟩ := ih later
        have same : z = v := by
          by_cases owner : own = w.owner own x
          · rw [show Root.binding own x = .binding (w.owner own x) x from congrArg (fun a => Root.binding a x) owner,
                Store.root?_setRoot_self] at found
            exact (Option.some.inj found).symm
          · rw [Store.root?_setRoot_other _ _ (by simp [owner])] at found
            exact Option.some.inj (found.symm.trans get)
        subst z
        simpa [stays] using result
      · rw [rest.keeps _ (by intro y hy e; exact later ((Root.binding.inj e).2 ▸ hy))]
        exact Store.root?_setRoot_self _ _ _
    · obtain ⟨z, found, result⟩ := ih ((List.mem_cons.mp mem).resolve_left eq)
      rw [Store.root?_setRoot_other _ _ (by simp [eq])] at found
      rw [Store.root?_setRoot_other _ _ (by simp [eq])] at result
      exact ⟨z, found, result⟩

theorem handBack_lookup (plain : r.redirect = [])
    (ran : execRow r (w.handBack own) t acc = .ok u evs ctl)
    {inside : Option MemberAt} {a : ActId} {names : List String} {x : String}
    (outer : w.outer = outerNames inside a names) (mem : x ∈ names)
    (sent : x ∈ w.bound.filter fun n => (Place.binding own n).outsideCopies) :
    ∃ v, t.root? (.binding own x) = some v ∧
      u.root? (.binding (homeIn inside a x) x) =
        if departing own v then t.root? (.binding (homeIn inside a x) x) else some v := by
  simpa only [outer_owner (own := own) outer mem] using
    (handBack plain ran).2.transfer sent

/-- Control at the suspended starter, including one inside a member. -/
def resume (inside : Option MemberAt) (fn : String) (pos : SPos) : SourcePt :=
  backTo inside { fn, pos, phase := loopLaunchPhase }

theorem resumed {inside : Option MemberAt} {fn : String} {pos : SPos} {c : SiteCode}
    (fits : ∀ v, inside = some v → v.region.isPrefixOf pos = true ∧ v.fn = fn)
    (site : c.isLoop fn pos = true) :
    (resume inside fn pos).inside = inside ∧ c.between (resume inside fn pos) = true ∧
    c.loopStep (resume inside fn pos) = true := by
  cases inside with
  | none => simp [resume, backTo, SourcePt.inside, SiteCode.between, SiteCode.loopStep, site]
  | some v =>
    obtain ⟨prefix_, rfl⟩ := fits v rfl
    simp [resume, backTo, MemberAt.next, prefix_, SourcePt.inside, SiteCode.between, SiteCode.loopStep, site]

theorem hidden_return {c : SiteCode} {pt : SourcePt} (role : pt.caller = some (.member w))
    (phase : pt.phase = memberReturnPhase) (iter : c.iteration w = true) :
    c.loopStep pt = true ∧ c.between pt = true := by
  simp [SiteCode.loopStep, SiteCode.between, role, phase, iter]

theorem saved {pt : SourcePt} {lo hi : Int} {refs : List (String × Held)} {inside : Option MemberAt}
    (role : pt.caller = some (.launch (some (lo, hi)) refs inside)) (c : SiteCode) :
    pt.sourcePhase = 2 ∧ pt.inside = inside ∧ c.between pt = false := by
  simp [SourcePt.sourcePhase, SourcePt.inside, SiteCode.between, role]

theorem prepared {names : List String} {home : String → ActId}
    {args : List (String × Held)} {k : List (String × Held) → SourcePt}
    (h : execRow r (readRefs home names args (fun refs => .finish (.goto (k refs)))) t acc = .ok u evs ctl) :
    u = t ∧ ∃ refs, ctl = .goto (k refs) ∧ refs.map Prod.fst = args.map Prod.fst ++ names ∧
      ∀ x ∈ refs, x ∈ args ∨ t.get? ((Place.binding (home x.1) x.1).redirectBy r.redirect) = some x.2 := by
  induction names generalizing acc args with
  | nil =>
    simp only [readRefs, execRow] at h
    cases h
    exact ⟨rfl, args, rfl, by simp, fun _ hx => .inl hx⟩
  | cons n ns ih =>
    rw [readRefs] at h
    obtain ⟨v, _, get, _, next⟩ := readTrace h
    obtain ⟨same, refs, go, eq, reads⟩ := ih next
    refine ⟨same, refs, go, by simpa using eq, fun x hx => ?_⟩
    rcases reads x hx with added | found
    · rcases List.mem_append.mp added with old | new
      · exact .inl old
      · cases List.mem_singleton.mp new
        exact .inr get
    · exact .inr found

variable {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {lo hi : Int}

/-- The starter may itself be an iteration. Keep the enclosing member
while moving the guard and the update to the bindings it actually uses. -/
def withinFrame (inside : Option MemberAt) (a : ActId) (row : Row SourcePt) :=
  match inside with
  | none => row
  | some v => v.row a row

variable {inside : Option MemberAt}

theorem readIn (a : ActId) (n : String) (k : Held → Row SourcePt) :
    withinFrame inside a (.read (Place.binding a n) k) =
    .read (Place.binding (homeIn inside a n) n) fun v => withinFrame inside a (k v) := by
  cases inside <;> simp [withinFrame, MemberAt.row, MemberAt.place, Place.binding, homeIn]

theorem gotoIn (a : ActId) (p : SourcePt) :
    withinFrame inside a (.finish (.goto p)) = .finish (.goto (backTo inside p)) := by
  cases inside <;> rfl

theorem refsIn (a : ActId) (names : List String) (args : List (String × Held))
    (k : List (String × Held) → SourcePt) :
    withinFrame inside a (readRefs (fun _ => a) names args (fun xs => .finish (.goto (k xs)))) =
    readRefs (homeIn inside a) names args (fun xs => .finish (.goto (backTo inside (k xs)))) := by
  induction names generalizing args with
  | nil => exact gotoIn _ _
  | cons n ns ih => simp only [readRefs, readIn, ih]

private theorem writeIn (a : ActId) (n : String) (x : Int) (p : SourcePt) :
    withinFrame inside a (.write (Place.binding a n) (.owned (.int 64 false x)) (.finish (.goto p))) =
    .write (Place.binding (homeIn inside a n) n) (.owned (.int 64 false x))
      (.finish (.goto (backTo inside p))) := by
  cases inside <;> simp [withinFrame, MemberAt.row, MemberAt.place, Place.binding, homeIn,
    MemberAt.held, MemberAt.control, backTo]

/-- A failed test preserves the actual lower value even for a descending range.
A successful test records both values before any member is installed. -/
theorem guardRow (info : posInfo fn pt.pos = some pi)
    (binder : t.get? ((Place.binding (homeIn inside own (loopBinder pi.stmt pt.pos)) (loopBinder pi.stmt pt.pos)).redirectBy r.redirect) =
      some (.owned (.int 64 false lo)))
    (upper : t.get? ((Place.binding (homeIn inside own (hiddenName "upper" pt.pos)) (hiddenName "upper" pt.pos)).redirectBy r.redirect) =
      some (.owned (.int 64 false hi)))
    (h : execRow r (withinFrame inside own (loopHeaderRow fn pt own)) t acc = .ok u evs ctl) :
    u = t ∧ ((hi ≤ lo ∧ ctl = .goto (backTo inside { pt with phase := leavePhase 1 })) ∨
      (lo < hi ∧ ∃ refs, ctl = .goto (backTo inside { fn := pt.fn, pos := pt.pos, phase := loopLaunchPhase, caller := some (.launch (some (lo, hi)) refs none) }) ∧ refs.map Prod.fst = usedRefs fn [pt.pos] ∧
        ∀ x ∈ refs, t.get? ((Place.binding (homeIn inside own x.1) x.1).redirectBy r.redirect) = some x.2)) := by
  simp only [loopHeaderRow, info, readIn] at h
  obtain ⟨_, _, read, _, row⟩ := readTrace h
  cases binder.symm.trans read
  obtain ⟨_, _, read', _, row'⟩ := readTrace row
  cases upper.symm.trans read'
  simp only at row'
  split at row'
  · rename_i lt
    rw [refsIn] at row'
    obtain ⟨same, refs, go, names, reads⟩ := prepared (k := fun refs =>
      backTo inside { fn := pt.fn, pos := pt.pos, phase := loopLaunchPhase, caller := some (.launch (some (lo, hi)) refs none) }) row'
    exact ⟨same, .inr ⟨lt, refs, go, names, fun x hx => (reads x hx).resolve_left List.not_mem_nil⟩⟩
  · rename_i ge
    simp only [gotoIn, execRow] at row'
    cases row'
    exact ⟨rfl, .inl ⟨by omega, rfl⟩⟩

theorem endRow (info : posInfo fn pt.pos = some pi) (plain : r.redirect = [])
    (upper : t.get? (Place.binding (homeIn inside own (hiddenName "upper" pt.pos)) (hiddenName "upper" pt.pos)) = some (.owned (.int 64 false hi)))
    (h : execRow r (withinFrame inside own (loopEndRow fn pt own)) t acc = .ok u evs ctl) :
    u = t.setRoot (.binding (homeIn inside own (loopBinder pi.stmt pt.pos)) (loopBinder pi.stmt pt.pos)) (some (.owned (.int 64 false hi))) ∧
    ctl = .goto (backTo inside { pt with phase := 2 }) := by
  simp only [loopEndRow, info, readIn] at h
  obtain ⟨_, _, read, _, row⟩ := readTrace h
  rw [plain] at read
  cases upper.symm.trans read
  simp only [writeIn] at row
  obtain ⟨_, _, next⟩ := write_ok plain row
  simp only [execRow] at next
  cases next
  exact ⟨rfl, rfl⟩

end Kernel.DescribeProof.Loop

#print axioms Kernel.DescribeProof.Loop.handBackTrace
#print axioms Kernel.DescribeProof.Loop.handBinding
