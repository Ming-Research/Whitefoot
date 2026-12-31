module

public import Whitefoot.DescribeProof.MemberFrames
public import Whitefoot.OwnProofs.Store

/-! The ordered loop's physical rows. The two intermediate points have no
source arrival. A saved range, in contrast, still stands at the test. -/

@[expose] public section


namespace Kernel.DescribeProof.Loop

variable {w : MemberAt} {own : ActId} {r : StrandReach} {t u : Store}
  {acc evs : List RowEvent} {ctl : Control SourcePt}

private theorem read_ok {p : Place} {k : Held → Row SourcePt}
    (h : execRow r (.read p k) t acc = .ok u evs ctl) :
    ∃ v more, t.get? (p.redirectBy r.redirect) = some v ∧ execRow r (k v) t more = .ok u evs ctl := by
  simp only [execRow] at h
  split at h
  · rename_i v _ get
    exact ⟨v, _, get, h⟩
  · cases h

private theorem write_ok {a : ActId} {n : String} {v : Held} {next : Row SourcePt}
    (plain : r.redirect = [])
    (h : execRow r (.write (Place.binding a n) v next) t acc = .ok u evs ctl) :
    ∃ more, execRow r next (t.setRoot (.binding a n) (some v)) more = .ok u evs ctl := by
  simp only [execRow, plain] at h
  split at h
  · rename_i store _ put
    change some (t.setRoot (.binding a n) (some v)) = some store at put
    cases put
    exact ⟨_, h⟩
  · cases h

def departing (a : ActId) (v : Held) : Bool :=
  v.places.any fun p => match p.root with
    | .binding b _ => b == a
    | _ => false

/-- Expose the two actual accesses at the current hand-back position.
The skip case emits just the read and cannot refresh the outer record. -/
theorem handBackHead {x : String} {xs : List String}
    (plain : r.redirect = [])
    (ran : execRow r (w.handBackEach own (x :: xs)) t acc = .ok u evs ctl) :
    let src := Place.binding own x
    let dst := Place.binding (w.owner own x) x
    let read : Access := {kind := .read, place := src}
    let write : Access := {kind := .write, place := dst}
    ∃ v, t.get? src = some v ∧
      if departing own v then
        execRow r (w.handBackEach own xs) t (acc ++ [.access read none]) = .ok u evs ctl
      else
        execRow r (w.handBackEach own xs) (t.setRoot dst.root (some v))
          ((acc ++ [.access read none]) ++ RowEvent.ofWrite write dst v) = .ok u evs ctl := by
  rw [MemberAt.handBackEach] at ran
  simp only [execRow, plain] at ran
  split at ran
  · rename_i v _ get
    refine ⟨v, get, ?_⟩
    split at ran
    · rename_i skip
      rw [ite_eq_left (show departing own v = true from skip)]
      exact ran
    · rename_i put
      rw [ite_eq_right (show ¬ departing own v = true from put)]
      simp only [execRow, plain] at ran
      split at ran
      · rename_i next _ stored
        change some (t.setRoot (.binding (w.owner own x) x) (some v)) = some next at stored
        cases stored
        exact ran
      · cases ran
  · cases ran

#print axioms handBackHead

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

theorem handBack (plain : r.redirect = [])
    (h : execRow r (w.handBack own) t acc = .ok u evs ctl) :
    ctl = .ret [] ∧ Handed w own (w.bound.filter fun n => (Place.binding own n).outsideCopies) t u := by
  suffices ∀ ns t acc, execRow r (w.handBackEach own ns) t acc = .ok u evs ctl →
      ctl = .ret [] ∧ Handed w own ns t u from this _ _ _ h
  intro ns
  induction ns with
  | nil =>
    intro t acc run
    simp only [MemberAt.handBackEach, execRow] at run
    cases run
    exact ⟨rfl, .done _⟩
  | cons n ns ih =>
    intro t acc run
    rw [MemberAt.handBackEach] at run
    obtain ⟨v, more, get, row⟩ := read_ok run
    rw [plain] at get
    split at row
    · rename_i skip
      obtain ⟨ret, rest⟩ := ih _ _ row
      exact ⟨ret, .skip get skip rest⟩
    · rename_i put
      obtain ⟨_, next⟩ := write_ok plain row
      obtain ⟨ret, rest⟩ := ih _ _ next
      exact ⟨ret, .put get (Bool.eq_false_iff.mpr put) rest⟩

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

private theorem prepared {names : List String} {home : String → ActId}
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
    obtain ⟨v, _, get, next⟩ := read_ok h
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

private theorem readIn (a : ActId) (n : String) (k : Held → Row SourcePt) :
    withinFrame inside a (.read (Place.binding a n) k) =
    .read (Place.binding (homeIn inside a n) n) fun v => withinFrame inside a (k v) := by
  cases inside <;> simp [withinFrame, MemberAt.row, MemberAt.place, Place.binding, homeIn]

private theorem gotoIn (a : ActId) (p : SourcePt) :
    withinFrame inside a (.finish (.goto p)) = .finish (.goto (backTo inside p)) := by
  cases inside <;> rfl

private theorem refsIn (a : ActId) (names : List String) (args : List (String × Held))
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
  obtain ⟨_, _, read, row⟩ := read_ok h
  cases binder.symm.trans read
  obtain ⟨_, _, read', row'⟩ := read_ok row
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
  obtain ⟨_, _, read, row⟩ := read_ok h
  rw [plain] at read
  cases upper.symm.trans read
  simp only [writeIn] at row
  obtain ⟨_, next⟩ := write_ok plain row
  simp only [execRow] at next
  cases next
  exact ⟨rfl, rfl⟩

end Kernel.DescribeProof.Loop
