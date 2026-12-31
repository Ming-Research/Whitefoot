module

public import Whitefoot.CallProof.FrameHomes
public import Whitefoot.CalleeRoles

/-! # The names of a source frame [REF-1, PAR-1]

What a function was passed stays with the activation that reached the
outermost site, which is the one a member's statement is read in
(`PointReading.act`). A rebound parameter does not change that. Any other
name has the owner that the member's own table gives it (`homeIn`). A call that
is a member of its own evaluates its operands as the caller's statement, so
every name there is the caller's.

`along` shows of an execution of an accepted source that each name's owner led
to the frame through launches alone (`NamesAlong`), whether the members run in
order or on strands of their own. A row that goes on in an activation keeps the
member and its table (`SameMember`). A launch installs in each member the names
its starter's frame reads (`Adopts`), and a callee begins in no member.
-/

@[expose] public section


namespace Kernel.CallProof

namespace SourceNaming

open DescribeProof.MemberStacks RowReasons SourceJoins CalleeRows

/-- The activation whose binding name `x` of a point's code stands for. -/
def home (pt : SourcePt) (act : ActId) (x : String) : ActId :=
  match pt.callAct? with
  | some caller => caller
  | none => if isEntryName x then PointReading.act pt act else homeIn pt.inside act x

theorem home_entry (pt : SourcePt) (act : ActId) (x : String) :
    home pt act (entryName x) = PointReading.act pt act := by
  unfold home
  cases called : pt.callAct? with
  | none => rw [ite_eq_left (ov_isEntryName x)]
  | some a =>
    show a = pt.callAct?.getD _
    rw [called]
    rfl

/-- The reading of a source's points. Nothing on the machine changes. -/
@[reducible] def naming : FrameNaming SourcePt where
  home := home
  saved pt act := PointReading.act pt act
  root pt act := swapOwner act (home pt act)
  view pt act s := s.renamed (swapOwner act (home pt act))
  sel pt act := MemberSelections.renamed (swapOwner act (home pt act))
  targets pt act tg t := (tg t).map (MemberSelections.renamed (swapOwner act (home pt act)))
  saved_eq := home_entry
  root_eq _ _ := rfl
  view_eq _ _ _ := rfl
  sel_eq _ _ := rfl
  targets_eq _ _ _ _ := rfl

variable {g h : Frame SourcePt}

/-- Outside a member every name is the frame's own. -/
theorem ordinary (plain : g.point.callAct? = none) (outside : g.point.inside = none) (x : String) :
    home g.point g.act x = g.act := by
  have saved : PointReading.act g.point g.act = g.act := by
    show g.point.callAct?.getD ((g.point.inside.map (·.base)).getD g.act) = g.act
    rw [plain, outside]
    rfl
  unfold home
  simp [plain, outside, saved, homeIn]

private theorem seen_lookup (inside : Option MemberAt) (a : ActId) (x : String)
    (names : List String) (mem : x ∈ names) :
    (seenNames inside a names).lookup x = some (homeIn inside a x) := by
  induction names with
  | nil => cases mem
  | cons n ns ih =>
    by_cases eq : x = n
    · subst n
      simp [seenNames]
    · have tail := ih ((List.mem_cons.mp mem).resolve_left eq)
      have miss : (x == n) = false := beq_false_of_ne eq
      simpa [seenNames, List.lookup, miss] using tail

/-- A name declared outside a member uses the installed table. -/
theorem inherited {w : MemberAt} {names : List String} {x : String} (var : isEntryName x = false)
    (parent : g.point.callAct? = none) (child : h.point.callAct? = none)
    (inside : h.point.inside = some w) (seen : w.seen = seenNames g.point.inside g.act names)
    (mem : x ∈ names) (outside : w.keeps x = false) :
    home h.point h.act x = home g.point g.act x := by
  simp [home, var, parent, child, inside, homeIn, MemberAt.home, outside, seen,
    seen_lookup g.point.inside g.act x names mem]

theorem kept {w : MemberAt} {x : String} (var : isEntryName x = false) (plain : g.point.callAct? = none)
    (inside : g.point.inside = some w) (local_ : w.keeps x = true) : home g.point g.act x = g.act := by
  simp [home, var, plain, inside, homeIn, MemberAt.home, local_]

/-- A launch gives each member the starter's passed references, whether it
runs the member in order or on a strand of its own. -/
theorem saved_launched (role : CalleeRows.Wraps g.readAct h.point) : h.readAct = g.readAct := by
  obtain ⟨_, _, entry⟩ := role
  exact readAct_of_some entry

/-! ## What a row does to the names -/

private theorem seen_cases (inside : Option MemberAt) (a : ActId) (x : String) (names : List String) :
    (seenNames inside a names).lookup x = none ∨ (seenNames inside a names).lookup x = some (homeIn inside a x) := by
  induction names with
  | nil => exact .inl rfl
  | cons n ns ih =>
    by_cases eq : x = n
    · exact .inr (seen_lookup inside a x _ (by rw [eq]; exact List.mem_cons_self))
    · have miss : (x == n) = false := beq_false_of_ne eq
      simpa [seenNames, List.lookup, miss] using ih

/-- A member's point `e` reads each name as frame `f` does, or as its own, and
has what the function was passed from where `f` has it. -/
def Adopts (f : Frame SourcePt) (e : SourcePt) : Prop :=
  ∀ a, PointReading.act e a = f.readAct ∧ ∀ x, home e a x = home f.point f.act x ∨ home e a x = a

theorem Adopts.within {f : Frame SourcePt} (uncalled : f.point.callAct? = none) {w : MemberAt} {names : List String}
    (base : w.base = reaching f.point.inside f.act) (seen : w.seen = seenNames f.point.inside f.act names)
    (q : SourcePt) : Adopts f (w.next q) := by
  intro a
  have read : f.readAct = reaching f.point.inside f.act := by
    show f.point.callAct?.getD _ = _
    rw [uncalled]
    rfl
  have saved : PointReading.act (w.next q) a = f.readAct := by
    rw [read, ← base]
    show (w.next q).callAct?.getD (((w.next q).inside.map (·.base)).getD a) = w.base
    rw [w.next_called q, next_inside w q]
    rfl
  refine ⟨saved, fun x => ?_⟩
  cases var : isEntryName x with
  | true =>
    have here : home (w.next q) a x = PointReading.act (w.next q) a := by simp [home, w.next_called q, var]
    have there : home f.point f.act x = PointReading.act f.point f.act := by simp [home, uncalled, var]
    exact .inl (here.trans (saved.trans there.symm))
  | false =>
    have here : home (w.next q) a x = w.home a x := by simp [home, w.next_called q, var, next_inside w q, homeIn]
    have there : home f.point f.act x = homeIn f.point.inside f.act x := by simp [home, uncalled, var]
    rw [here, there]
    unfold MemberAt.home
    cases w.keeps x with
    | true => exact .inr (ite_eq_left rfl)
    | false =>
      rw [ite_eq_right Bool.false_ne_true, seen]
      rcases seen_cases f.point.inside f.act x names with eq | eq <;> rw [eq]
      · exact .inr rfl
      · exact .inl rfl

/-- What a run makes of one of its statements reads the starter's names. -/
theorem Adopts.site {f : Frame SourcePt} (uncalled : f.point.callAct? = none) {prm : RowParams} {src : Source}
    {s : SourceSite} {body : SourceFn} {refs : List (String × Held)} {p : SPos} {e : SourcePt × List (String × Held)}
    (h : siteMember prm src s body f.point.inside f.act refs p = .ok e) : Adopts f e.1 := by
  unfold siteMember at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i shape
          cases h
          have outside : f.point.inside = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp shape).1
          have free : f.point.memberOf = none := by
            rw [memberOf_uncalled uncalled, outside]
            rfl
          exact fun a => ⟨(readAct_of_none free).symm, fun x => .inl (ordinary uncalled outside x).symm⟩
        · cases h
          exact Adopts.within uncalled rfl rfl _

/-- Where a row of `f` leads: on in the member `f` stands in, to a function
outside any, or to members that read the names of `f`. -/
def Hands (f : Frame SourcePt) (ctl : Control SourcePt) : Prop :=
  ctl.Leads (fun q => q.memberOf = none) (SameMember f.point) ∨
    ∃ entries cells next, ctl = .overlap entries cells next ∧ SameMember f.point next ∧ ∀ e ∈ entries, Adopts f e.1

private theorem site_hands {code : SiteCode} {s : SourceSite} {f : Frame SourcePt} (site : code.siteAt f.point = some s) :
    RowFinishes (Hands f) (siteRow code.base.params code.base.source s f.point f.act) := by
  have uncalled : f.point.callAct? = none := by
    cases called : f.point.callAct? with
    | none => rfl
    | some a =>
      obtain ⟨⟨fn, pos, phase, who⟩, act, dests, origin⟩ := f
      have role : who = some (.call a) := called_role called
      subst role
      rw [SiteCode.no_launch] at site
      cases site
  have back : ∀ q : SourcePt, q.caller = none → SameMember f.point (backTo f.point.inside q) := by
    intro q plain
    obtain ⟨inside, called⟩ := back_inside f.point.inside plain
    exact ⟨by rw [memberOf_uncalled called, memberOf_uncalled uncalled, inside], called.trans uncalled.symm, inside⟩
  unfold siteRow
  split
  · exact .outside _
  rename_i body fn
  split
  · split
    rotate_left
    · refine readRefs_finishes _ (fun refs => .finish _ (.inl ?_)) _ _
      have here : SourcePt.callAct? { f.point with caller := some (.launch none refs f.point.inside) } = none := rfl
      exact ⟨(memberOf_uncalled here).trans (memberOf_uncalled uncalled).symm, here.trans uncalled.symm, rfl⟩
    split
    · exact .outside _
    rename_i ms ok
    split
    · exact .outside _
    refine .finish _ (.inr ⟨ms, _, _, rfl, back _ rfl, ?_⟩)
    intro e he
    obtain ⟨p, _, at_⟩ := SourceCopies.mapM_ok_mem ok e he
    exact Adopts.site uncalled at_
  · split
    · refine .finish _ (.inr ⟨_, _, _, rfl, back _ rfl, ?_⟩)
      intro e he
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      exact Adopts.within uncalled rfl rfl _
    · exact .outside _

private theorem row_hands {c : Started SiteCode} {ty : SourceTyping} (i : CalleeRows.Inputs c ty) {f : Frame SourcePt}
    {ctl : Control SourcePt} (good : c.code.Good f.point) (ends : Ends c f ctl) :
    ctl.Settled c.code.Good ∧ Hands f ctl := by
  obtain ⟨reach, before, store, events, row⟩ := ends
  have settled := (i.rows good row).1
  refine ⟨settled, ?_⟩
  cases site : c.code.siteAt f.point with
  | none => exact .inl (nonSiteMembers (b := c) (f := f) i.accepts i.texts i.once good site row settled)
  | some s =>
    change execRow reach (c.code.rowAt f.point f.act) before [] = _ at row
    simp only [SiteCode.rowAt, site] at row
    exact own_execRow_finishes reach (site_hands site) row

private theorem settled_on {G : SourcePt → Prop} {ctl : Control SourcePt} (h : ctl.Settled G) {q : SourcePt}
    (mem : q ∈ ctl.continuations) : G q := by
  cases ctl <;> first
    | exact absurd mem List.not_mem_nil
    | (obtain rfl := List.mem_singleton.mp mem
       first
        | exact h
        | exact h.2
        | exact h.elim)

private theorem settled_enters {G : SourcePt → Prop} {ctl : Control SourcePt} (h : ctl.Settled G) {e : SourcePt}
    (enters : Enters ctl e) : G e := by
  cases enters with
  | call => exact h.1
  | start => exact h.1
  | tail => exact h
  | member mem =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact h.1 x hx

private theorem Hands.on {f : Frame SourcePt} {ctl : Control SourcePt} (h : Hands f ctl) {q : SourcePt}
    (mem : q ∈ ctl.continuations) : SameMember f.point q := by
  rcases h with leads | ⟨_, _, _, rfl, same, _⟩
  · cases ctl <;> first
      | exact absurd mem List.not_mem_nil
      | (obtain rfl := List.mem_singleton.mp mem
         first
          | exact leads
          | exact leads.2
          | exact leads.elim)
  · obtain rfl := List.mem_singleton.mp mem
    exact same

private theorem same_names {p q : SourcePt} (same : SameMember p q) (a : ActId) :
    PointReading.act q a = PointReading.act p a ∧ ∀ x, home q a x = home p a x := by
  have saved : PointReading.act q a = PointReading.act p a := by
    show q.callAct?.getD ((q.inside.map (·.base)).getD a) = p.callAct?.getD ((p.inside.map (·.base)).getD a)
    rw [same.2.1, same.2.2]
  refine ⟨saved, fun x => ?_⟩
  unfold home
  rw [saved, same.2.1, same.2.2]

/-! ## An execution -/

section
attribute [local instance] naming
variable {T K : Type} {prog : Prog T K} {c : Started SiteCode} {r : Realization T SourcePt} {env : Env}
  {ms : Nat → Machine SourcePt} {p : Nat}

/-- What the function of activation `act` was passed is kept at `owner`: at
`act` where a call began it, and else where the frame that launched it has it. -/
inductive Passed (prog : Prog T K) (r : Realization T SourcePt) (c : Started SiteCode) (env : Env)
    (ms : Nat → Machine SourcePt) (n : Nat) : ActId → ActId → Prop
  | first : Passed prog r c env ms n (startFrame (P := SourcePt) c).act (startFrame (P := SourcePt) c).act
  | call {j : Nat} {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {act : ActId} {gn : String} {k : Nat}
      {gf : Fn T K} {gb : BodyView T} {site : CallSite} :
      BeginsAt c env (ms j) s st g (ms (j + 1)) act → j < n → AtNode prog r g.point gn k gf gb →
      (gb.node k).callSite? = some site → Passed prog r c env ms n act act
  | member {j : Nat} {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {act owner : ActId} {gn : String}
      {k : Nat} {gf : Fn T K} {gb : BodyView T} :
      Passed prog r c env ms n g.act owner → BeginsAt c env (ms j) s st g (ms (j + 1)) act → j < n →
      AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = none → Passed prog r c env ms n act owner

theorem Passed.mono {n n' : Nat} (le : n ≤ n') {a b : ActId} (h : Passed prog r c env ms n a b) :
    Passed prog r c env ms n' a b := by
  induction h with
  | first => exact .first
  | call begins lt at₀ node => exact .call begins (Nat.lt_of_lt_of_le lt le) at₀ node
  | member _ begins lt at₀ node ih => exact .member ih begins (Nat.lt_of_lt_of_le lt le) at₀ node

theorem Passed.unique (run : RunTo c env ms p) {a b : ActId} (one : Passed prog r c env ms p a b) :
    ∀ {a' b' : ActId}, Passed prog r c env ms p a' b' → a = a' → b = b' := by
  induction one with
  | first =>
    intro a' b' two eq
    cases two with
    | first => rfl
    | call begins lt _ _ => exact absurd eq.symm (begun_not_first run begins lt)
    | member _ begins lt _ _ => exact absurd eq.symm (begun_not_first run begins lt)
  | call begins lt at₀ node =>
    intro a' b' two eq
    cases two with
    | first => exact absurd eq (begun_not_first run begins lt)
    | call _ _ _ _ => exact eq
    | member _ begins' lt' at₁ none_ =>
      subst eq
      obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' lt'
      obtain ⟨_, rfl, _, rfl⟩ := at₀.same at₁
      rw [node] at none_
      cases none_
  | member _ begins lt at₀ none_ ih =>
    intro a' b' two eq
    cases two with
    | first => exact absurd eq (begun_not_first run begins lt)
    | call begins' lt' at₁ node =>
      subst eq
      obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' lt'
      obtain ⟨_, rfl, _, rfl⟩ := at₀.same at₁
      rw [node] at none_
      cases none_
    | member before begins' lt' _ _ =>
      subst eq
      obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' lt'
      exact ih before rfl

/-- Activation `a` stands at the point `q`, whose names have owners that led
to it. -/
structure Stands (prog : Prog T K) (r : Realization T SourcePt) (c : Started SiteCode) (env : Env)
    (ms : Nat → Machine SourcePt) (n : Nat) (q : SourcePt) (a : ActId) : Prop where
  good : c.code.Good q
  homes : ∀ h : Frame SourcePt, h.point = q → h.act = a → ∀ x, NameHome prog r c env ms n x (home q a x) h
  passed : Passed prog r c env ms n a (PointReading.act q a)

private theorem Stands.free {n : Nat} {q : SourcePt} {a : ActId} (good : c.code.Good q) (free : q.memberOf = none)
    (passed : Passed prog r c env ms n a a) : Stands prog r c env ms n q a := by
  obtain ⟨plain, outside⟩ := free_parts free
  have own : ∀ x, home q a x = a := ordinary (g := { point := q, act := a, origin := [] }) plain outside
  have saved : PointReading.act q a = a := readAct_of_none (f := { point := q, act := a, origin := [] }) free
  refine ⟨good, ?_, by rw [saved]; exact passed⟩
  rintro h rfl rfl x
  exact .localAt (own x) rfl

variable [DecidableEq T] [TypeSys T] [ContractReads K]

private theorem carried {ty : SourceTyping} (i : CalleeRows.Inputs c ty) (laid : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn)
    (run : RunTo c env ms p) : Carried c env ms p (fun n => Stands prog r c env ms n) where
  later le h := ⟨h.good, fun g pt act x => (h.homes g pt act x).mono le, h.passed.mono le⟩
  start := Stands.free
    (siteCode_rowsSettle (c := c) i.accepts i.formed (sitesFollow_of_formed i.formed) i.texts i.once).entry
    (memberOf_plain c.code.entry_caller) .first
  goes := by
    intro n f ctl q _ h ends mem
    obtain ⟨settled, hands⟩ := row_hands i h.good ends
    obtain ⟨saved, names⟩ := same_names (hands.on mem) f.act
    refine ⟨settled_on settled mem, fun g pt act x => ?_, by rw [saved]; exact h.passed⟩
    have here : g.home x = f.home x := by
      show home g.point g.act x = home f.point f.act x
      rw [pt, act, names]
    rw [names]
    cases h.homes f rfl rfl x with
    | localAt eq home => exact .localAt (eq.trans act.symm) (here.trans home)
    | member before begins lt at₀ none_ home =>
      exact .member before (by rw [act]; exact begins) lt at₀ none_ (here.trans home)
  enters := by
    intro n f ctl e act s x lt h ends enters begins
    obtain ⟨settled, hands⟩ := row_hands i h.good ends
    have good := settled_enters settled enters
    obtain ⟨hst, hfr⟩ := running_mem begins.running
    obtain ⟨fn, at_, _⟩ := (laid.frames_known self run n (Nat.le_of_lt lt) x hst).1 f hfr
    have free : ∀ {site : CallSite} {k : Nat} {gf : Fn T K} {gb : BodyView T}, AtNode prog r f.point fn k gf gb →
        (gb.node k).callSite? = some site → e.memberOf = none → Stands prog r c env ms (n + 1) e act :=
      fun node call outside => .free good outside (.call begins (Nat.lt_succ_self n) node call)
    cases enters with
    | call =>
      obtain ⟨k, gf, gb, site, node, _, call, _⟩ := laid.calls at_ ends rfl
      rcases hands with leads | ⟨_, _, _, eq, _⟩
      · exact free node call leads.1
      · cases eq
    | start =>
      obtain ⟨k, gf, gb, site, node, _, call, _⟩ := laid.calls at_ ends rfl
      rcases hands with leads | ⟨_, _, _, eq, _⟩
      · exact free node call leads.1
      · cases eq
    | tail =>
      obtain ⟨k, gf, gb, site, node, _, call, _⟩ := laid.transfers self at_ ends
      rcases hands with leads | ⟨_, _, _, eq, _⟩
      · exact free node call leads
      · cases eq
    | member mem =>
      obtain ⟨k, gf, gb, node, _, none_, _⟩ := laid.overlaps at_ ends mem
      rcases hands with leads | ⟨_, _, _, eq, _, all⟩
      · exact leads.elim
      cases eq
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp mem
      obtain ⟨saved, names⟩ := all entry hentry act
      refine ⟨good, fun g pt same x => ?_, ?_⟩
      · rcases names x with eq | eq
        · rw [eq]
          refine .member ((h.homes f rfl rfl x).mono (Nat.le_succ n)) (by rw [same]; exact begins)
            (Nat.lt_succ_self n) node none_ ?_
          show home g.point g.act x = home f.point f.act x
          rw [pt, same, eq]
        · rw [eq]
          refine .localAt same.symm ?_
          show home g.point g.act x = act
          rw [pt, same, eq]
      · rw [saved]
        exact .member (h.passed.mono (Nat.le_succ n)) begins (Nat.lt_succ_self n) node none_

/-- In every execution of an accepted source, taken launches or not, each name
of each frame has an owner that led to it. -/
theorem along {ty : SourceTyping} (i : CalleeRows.Inputs c ty) (laid : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn)
    (run : RunTo c env ms p) : NamesAlong prog r c env ms p := by
  have all : ∀ {t : Nat}, t ≤ p → ∀ {y : Strand SourcePt}, y ∈ (ms t).strands → ∀ {h : Frame SourcePt}, h ∈ y.frames →
      Stands prog r c env ms t h.point h.act :=
    fun le _ hy _ hh => ((carried i laid self run).frames run _ le _ hy).1 _ hh
  refine ⟨fun t le y hy h hh x => (all le hy hh).homes h rfl rfl x, ?_⟩
  intro t t' le le' y hy h hh y' hy' h' hh' same
  exact ((all le hy hh).passed.mono le).unique run ((all le' hy' hh').passed.mono le') same

end

#print axioms ordinary
#print axioms inherited
#print axioms saved_launched
#print axioms along

end SourceNaming

end Kernel.CallProof
