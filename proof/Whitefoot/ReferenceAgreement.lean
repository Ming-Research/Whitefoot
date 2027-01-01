module

public import Whitefoot.ReferenceInputs
public import Whitefoot.ConcurrencyProof.PlacesAbove

/-! # The store and the record agree at a return

A member's last row decides by the stored places whether to hand a reference
back (`HandBack.departing`). The ledger decides by the recorded target
(`MemberAt.targetsOutside`). Were they to differ, the record would no longer
describe the store. `handBackAgrees` proves that at the return of a member
that the checks admit both hand back every name it owes.

The exit check finds every target the name may have there outside the member
(`RefFlow.outsideRoot`), so the recorded one is. By the evidence of the prefix
(`Backed`) the stored value is the selection of that target's path, and no step
of a path leaves the root it starts at. What remains is where the root lies: in
an activation that the member was launched from, or, for a parameter, among
what such an activation received.
-/

@[expose] public section


namespace Kernel.ReferenceSelection

/-! ## The activations a member sees are older than its own -/

def Older (b a : ActId) : Prop := b.1 <+: a.1 ∧ b.1 ≠ a.1

/-- Each name declared outside a member is of an activation that the member's
own strand descends from. -/
def SeenOlder (a : ActId) (p : SourcePt) : Prop :=
  ∀ v, p.inside = some v → ∀ x ∈ v.seen, Older x.2 a

private theorem lookup_mem {B : Type} {k : String} {b : B} :
    ∀ {l : List (String × B)}, l.lookup k = some b → (k, b) ∈ l
  | [], h => by simp at h
  | (x, c) :: rest, h => by
    by_cases same : k = x
    · subst same
      simp at h
      simp [h]
    · have other : (k == x) = false := beq_eq_false_iff_ne.mpr same
      simp only [List.lookup, other] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

private theorem next_inside (v : MemberAt) (q : SourcePt) : (v.next q).inside = some v := by
  unfold MemberAt.next
  split
  · split <;> rfl
  · rfl

variable {inside : Option MemberAt} {act own : ActId}

theorem homeIn_above (before : ∀ v, inside = some v → ∀ x ∈ v.seen, Older x.2 act) (n : String) :
    (homeIn inside act n).1 <+: act.1 := by
  cases inside with
  | none => exact List.prefix_rfl
  | some w =>
    change (w.home act n).1 <+: act.1
    unfold MemberAt.home
    split
    · exact List.prefix_rfl
    · cases seen : w.seen.lookup n with
      | none => exact List.prefix_rfl
      | some b => exact (before w rfl (n, b) (lookup_mem seen)).1

theorem seenNames_older {i : Nat} (before : ∀ v, inside = some v → ∀ x ∈ v.seen, Older x.2 act)
    (child : own.1 = act.1 ++ [i]) (names : List String) :
    ∀ x ∈ seenNames inside act names, Older x.2 own := by
  intro x mem
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp mem
  change Older (homeIn inside act n) own
  have up := homeIn_above before n
  refine ⟨up.trans (by rw [child]; exact List.prefix_append _ _), fun eq => ?_⟩
  have short := up.length_le
  have long := congrArg List.length (eq.trans child)
  rw [List.length_append, List.length_singleton] at long
  omega

theorem SeenOlder.reached {c : Started SiteCode} {env : Env} {m : M} {L : Ledger}
    (ok : ReferenceRun c.code) (past : Followed c env m L) (live : m.ended = none) :
    StandingFrames.On SeenOlder m := by
  induction past with
  | start =>
    intro y hy
    rw [List.mem_singleton.mp hy]
    refine StandingFrames.at_run rfl fun g hg => ?_
    rw [List.mem_singleton.mp hg]
    show SeenOlder c.start.act (Code.entry c.code)
    intro v inside
    simp [SourcePt.inside, c.code.entry_caller] at inside
  | @step u z R src before step ih =>
    have active : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some value =>
        exfalso
        cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at step
    refine (StandingFrames.stepAtFrame (K' := SeenOlder) before.reached step (ih active)
      (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) ?_).resolve_left (fun bad => bad live)
    intro g frame old prior id which st lookup out events control row
    subst src
    obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
      (n := z) step frame lookup row
    subst id
    have origin : g.act.1 = g.origin := by
      apply (FrameReach.struct_reaches before.reached).org _ (List.mem_of_find?_eq_some run.lookup) g
      rw [run.frames]
      exact List.mem_cons_self
    have same : ∀ q : SourcePt, q.inside = g.point.inside → SeenOlder g.act q :=
      fun q eq v h => prior v (eq.symm.trans h)
    have back : ∀ q : SourcePt, q.caller = none → (backTo g.point.inside q).inside = g.point.inside := by
      intro q plain
      cases g.point.inside with
      | none => simp [backTo, SourcePt.inside, plain]
      | some v => exact next_inside v q
    cases here : c.code.siteAt g.point with
    | some s =>
      refine SiteCode.siteMoves run here (fun refs _ _ => same _ rfl) ?_ ?_
      · intro fn es cells q _ form _ made _ plain
        refine ⟨same _ (back q plain), fun j e entry => ?_⟩
        obtain ⟨p, _, created⟩ :=
          (ReferenceChecks.runEntries (c := c.code) (pt := g.point) form made).2 j e entry
        obtain ⟨pi, _, ⟨_, _, shape⟩ | member⟩ := RowReasons.siteMember_entry created
        · rw [shape]
          intro v h
          simp [SourceSite.entry, SourcePt.inside] at h
        · rw [member]
          intro v h
          rw [next_inside] at h
          cases h
          exact seenNames_older prior (congrArg (· ++ [_]) origin.symm) (namesOutside fn p pi.here)
      · intro fn es cells pi a _ _ _ _
        refine ⟨same _ (back _ rfl), fun j e _ shape => ?_⟩
        rw [shape]
        intro v h
        rw [next_inside] at h
        cases h
        exact seenNames_older prior (congrArg (· ++ [_]) origin.symm)
          (namesOutside fn (s.first ++ [0]) (pi.header.filter (· != loopBinder pi.stmt s.first)))
    | none =>
      refine ok.source.moves before run step live here ?_ ?_ ?_
      · intro _ q free v h
        rw [free] at h
        cases h
      · intro w fn raw role _ _ q _ _ v h
        rw [next_inside] at h
        cases h
        exact prior w (by simp [SourcePt.inside, role])
      · intro q a plain _ _ v h
        simp [SourcePt.inside, plain] at h

/-- The root of a target outside the member has its home in an older activation. -/
theorem outsideHome {v : MemberAt} {x : BoundTarget} {q : TargetPlace} {name : String}
    (seen : ∀ x ∈ v.seen, Older x.2 own) (outside : v.targetsOutside x = true)
    (target : x.place = some q) (root : q.place.root.homeName = some name) : Older (v.home own name) own := by
  simp only [MemberAt.targetsOutside, target, Option.any_some, root, Option.all_some, Bool.and_eq_true,
    Bool.not_eq_true'] at outside
  obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp outside.2
  have home : v.home own name = b := by simp [MemberAt.home, outside.1, found]
  rw [home]
  exact seen _ (lookup_mem found)

/-! ## A path stays in the activation of its root -/

/-- The place is under no binding of the activation. -/
def Apart (own : ActId) (q : Place) : Prop := ∀ n, q.root ≠ .binding own n

def Clear (own : ActId) : Sel → Prop
  | .one p => Apart own p
  | .elems b ps => Apart own b.toPlace ∧ ∀ p ∈ ps, Apart own p

variable {val : Valuation} {x y : Sel} {s : StepR String} {ss : List (StepR String)} {ds : List Place}
  {st : Store} {h : Held}

theorem Hop.clear (hop : Hop val x s y ds) (start : Clear own x) : Clear own y := by
  cases hop with
  | field | payload | index => exact start
  | range =>
    refine ⟨start, fun q mem => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact start
  | element _ _ _ _ _ _ atIndex => exact start.2 _ (List.mem_of_getElem? atIndex)
  | slice => exact ⟨start.1, fun q mem => start.2 q (List.mem_of_mem_drop (List.mem_of_mem_take mem))⟩

theorem Walk.clear (walk : Walk val x ss y ds) (start : Clear own x) : Clear own y := by
  induction walk with
  | nil => exact start
  | cons head _ ih => exact ih (head.clear start)

theorem Holds.clear (held : Holds h x) (places : ∀ q ∈ h.places, Apart own q) : Clear own x := by
  cases h with
  | owned => exact held.elim
  | ref p ks =>
    cases held
    exact places p (by simp [Held.places, Held.targets])
  | range b ps ks =>
    cases held
    exact ⟨places b.toPlace (by simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base]),
      fun q mem => places q (by simp [Held.places, Held.targets, mem])⟩

theorem RootAt.clear {home : Homes} {root : SRoot} (start : RootAt st home root x)
    (binding : ∀ n, root = .binding n → home.act n ≠ own)
    (entry : ∀ n e, root = .refParam n →
      st.root? (.binding (home.act (entryName n)) (entryName n)) = some e → ∀ q ∈ e.places, Apart own q) :
    Clear own x := by
  cases start with
  | localRoot r => exact fun n eq => binding r rfl (Root.binding.inj eq).1
  | constant r =>
    intro n eq
    change Root.constant r = _ at eq
    cases eq
  | parameter r e _ copy held => exact held.clear (entry r e rfl copy)
  | state r o _ =>
    intro n eq
    change Root.state o = _ at eq
    cases eq

/-- A reference none of whose places is the member's own is handed back. -/
theorem Holds.stays (held : Holds h y) (clear : Clear own y) (keys : ∀ k ∈ h.selectors, Apart own k) :
    HandBack.departing own h = false := by
  have places : ∀ q ∈ h.places, Apart own q := by
    intro q mem
    cases h with
    | owned => exact held.elim
    | ref p ks =>
      cases held
      have cases_ : q = p ∨ q ∈ ks := by
        simpa [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors] using mem
      rcases cases_ with rfl | key
      · exact clear
      · exact keys q key
    | range b ps ks =>
      cases held
      have cases_ : q ∈ ps ∨ q = b.toPlace ∨ q ∈ ks := by
        simpa [Held.places, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors] using mem
      rcases cases_ with target | rfl | key
      · exact clear.2 q target
      · exact clear.1
      · exact keys q key
  unfold HandBack.departing
  rw [held.targets, Option.isNone_some, Bool.false_or]
  apply List.any_eq_false.mpr
  intro q mem test
  cases root : q.root with
  | binding a n =>
    simp only [root, beq_iff_eq] at test
    exact places q mem n (by rw [root, test])
  | state | constant | frozen | word => simp [root] at test

theorem Backed.stays {holder : Root} {home : Homes} {p : RPlace String}
    (backed : Backed st ⟨holder, home, p, ds⟩) (binding : ∀ n, p.root = .binding n → home.act n ≠ own)
    (entry : ∀ n e, p.root = .refParam n →
      st.root? (.binding (home.act (entryName n)) (entryName n)) = some e → ∀ q ∈ e.places, Apart own q) :
    ∃ h, st.root? holder = some h ∧ HandBack.departing own h = false := by
  obtain ⟨h, x, y, read, held, root, walk, keys⟩ := backed
  refine ⟨h, read, held.stays (walk.clear (root.clear binding entry)) ?_⟩
  intro k mem
  change KeysAt st home p.root h.selectors at keys
  cases r : p.root with
  | refParam n =>
    rw [r] at keys
    obtain ⟨e, copy, eq⟩ := keys
    rw [← eq] at mem
    exact entry n e r copy k (List.mem_append_right _ (List.mem_append_right _ mem))
  | binding _ | constant _ | state _ =>
    rw [r] at keys
    rw [show h.selectors = [] from keys] at mem
    cases mem

/-! ## The return -/

section Return

variable {c : Started SiteCode} {env : Env} {m n : M} {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt}
  {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
  {v : MemberAt} {d : ReferenceDelivery} {r : String}

/-- At the return of a member that the checks admit, the record and the store
both give back each name the member owes. `decoded` and `backed` are what the
induction of `Checked` establishes for the name in the store before the step.
`rows` is the premise of the safety statement that a row names only what its
frame may. It bounds what an enclosing call received as a parameter. -/
theorem handBackAgrees (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (past : Followed c env m L) (rows : RowsStayLocalIn c env m)
    (run : Launch.Running c env m t f fs store evs ctl) (role : f.point.caller = some (.member v))
    (last : f.point.phase = memberReturnPhase) (due : L.owed f.act = some d) (out : r ∈ d.names)
    {bases : List Place} {request : Request}
    (decoded : Name.request ⟨f, r, false, bases⟩ c.code L = some request) (backed : Backed m.store request) :
    L.sends v f.act r = true ∧ v.delivers f.act m.store r = true := by
  have present := List.mem_of_find?_eq_some run.lookup
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  have exit := (ReferenceRun.listedAndExits ok resumes past run.live).2 t present f facing
  obtain ⟨e, saved, _, sent⟩ := ReferenceDelivery.AtExit.sends ok resumes past run exit role last due out
  refine ⟨sent, ?_⟩
  obtain ⟨named, outside⟩ := Bool.and_eq_true_iff.mp sent
  rw [saved, Option.any_some] at outside
  have kept : v.keeps r = true := by
    unfold MemberAt.keeps
    rw [(Bool.and_eq_true_iff.mp named).1, Bool.or_true]
  have here : ∀ name, owner f name = v.home f.act name := by
    intro name
    simp [owner, homeIn, inside]
  have home : owner f r = f.act := by rw [here]; simp [MemberAt.home, kept]
  obtain ⟨p, path, rfl⟩ := Option.map_eq_some_iff.mp decoded
  simp only [Name.path, Name.view, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at path
  obtain ⟨w, _, path⟩ := Option.bind_eq_some_iff.mp path
  obtain ⟨q, actual, path⟩ := Option.bind_eq_some_iff.mp path
  have target : e.target.place = some q := by simpa [Ledger.now, saved] using actual
  have root := capture_root path
  have seen := SeenOlder.reached ok past run.live t present f facing v inside
  have up : ∀ name, q.place.root.homeName = some name → Older (owner f name) f.act := by
    intro name eq
    rw [here]
    exact outsideHome seen outside target eq
  obtain ⟨h, read, stays⟩ := Backed.stays (own := f.act) backed
    (fun name eq same => (up name (congrArg SRoot.homeName (root.symm.trans eq))).2 (congrArg Prod.fst same))
    (by
      intro name g eq copy k mem key bad
      have older := up (entryName name) (congrArg SRoot.homeName (root.symm.trans eq))
      have roots := (PlacesAbove.along rows past.reached (.refl _)).1.1.roots
      obtain ⟨a, _, same, local_⟩ := roots.lookup copy k mem
      have under : f.act.1 <+: a.1 := local_ f.act key bad
      rw [← (Root.binding.inj same).1] at under
      exact older.2 (older.1.eq_of_length (Nat.le_antisymm older.1.length_le under.length_le)))
  change m.store.root? (.binding (owner f r) r) = some h at read
  rw [home] at read
  refine Bool.and_eq_true_iff.mpr ⟨named, ?_⟩
  change ((m.store.root? (.binding f.act r)).any fun h => !HandBack.departing f.act h) = true
  rw [read, Option.any_some, stays]
  rfl

/-- The edge of a return, with both of its results derived. A caller of
`LocalInputs` takes `available` from the induction and supplies the rest as
for any other edge. -/
theorem returnedEdge (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (past : Followed c env m L) (rows : RowsStayLocalIn c env m)
    (run : Launch.Running c env m t f fs store evs ctl) (role : f.point.caller = some (.member v))
    (last : f.point.phase = memberReturnPhase) (due : L.owed f.act = some d) (out : r ∈ d.names)
    {before : Needs} (available : Available m.store before) {home dest : Homes} {p : RPlace String}
    {bases : List Place}
    (decoded : Name.request ⟨f, r, false, bases⟩ c.code L = some ⟨.binding f.act r, home, p, bases⟩)
    (prior : before.binding ⟨.binding f.act r, home, p, bases⟩)
    (back : ReturnRow c.code f.point v f.act m.store n.store r L p)
    (root : KeepsRoot m.store n.store home dest p.root) :
    RowChange c.code m n (.strand t.id) L before.binding ⟨.binding (v.owner f.act r) r, dest, p, bases⟩ := by
  have agree := handBackAgrees ok resumes past rows run role last due out decoded (available.binding _ prior)
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  exact .returned f v r home dest p bases frame role last (by rw [due]; rfl) agree.2 agree.1 prior back root

end Return

/-- Every group that the selection takes, in any accepted source: its members
hand back in the store exactly what they hand back in the ledger, which is
every name they owe. -/
theorem selectedHandBack (base : SourceCodeK)
    (accepted : ∃ ty, sourceRejections base.params base.source ty = [])
    (texts : ReaderTexts base.params base.source) {start : EntryStart} {received : start.Formed} {env : Env}
    {m : M} {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store}
    {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt} {d : ReferenceDelivery} {r : String}
    (past : Followed ⟨siteCodeOf base, start, received⟩ env m L)
    (rows : RowsStayLocalIn (⟨siteCodeOf base, start, received⟩ : Started SiteCode) env m)
    (run : Launch.Running (⟨siteCodeOf base, start, received⟩ : Started SiteCode) env m t f fs store evs ctl)
    (role : f.point.caller = some (.member v)) (last : f.point.phase = memberReturnPhase)
    (due : L.owed f.act = some d) (out : r ∈ d.names) {bases : List Place} {request : Request}
    (decoded : Name.request ⟨f, r, false, bases⟩ (siteCodeOf base) L = some request)
    (backed : Backed m.store request) :
    L.sends v f.act r = true ∧ v.delivers f.act m.store r = true :=
  have ok := selectedReferences base accepted texts
  handBackAgrees (c := ⟨siteCodeOf base, start, received⟩) ok.1 ok.2 past rows run role last due out decoded backed

#print axioms handBackAgrees
#print axioms returnedEdge
#print axioms selectedHandBack

end Kernel.ReferenceSelection
