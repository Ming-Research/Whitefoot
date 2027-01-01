module

public import Whitefoot.ContextParts
public import Whitefoot.RowReasons.Defs

/-!
# The points of a code with sites

A point an execution reaches is one of the source, of a member of a site, or
the launch of a site (`SiteCode.Placed`); a site's own row launches it or goes
on at such a point. Nothing here needs the lemmas on operands and on the
construct table's rows, which take long to check.
-/

@[expose] public section


namespace Kernel

variable {P : Type}

namespace RowReasons

/-! ## The rows of a code with sites -/

theorem ends_mono {K K' : Control P → Prop} {out : String → Prop} (h : ∀ c, K c → K' c) {row : Row P}
    (ends : RowEnds K out row) : RowEnds K' out row := by
  induction ends with
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | write p v n _ ih => exact .write _ _ _ ih
  | claim p u k _ ih => exact .claim _ _ _ ih
  | outside why hw => exact .outside why hw
  | finish c hc => exact .finish _ (h c hc)

/-- What the launch makes an entry of: a call launched outside any member, and
otherwise a member that runs the statement's rows. -/
theorem siteMember_entry {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn}
    {inside : Option MemberAt} {act : ActId} {refs : List (String × Held)} {p : SPos}
    {e : SourcePt × List (String × Held)} (h : siteMember prm src s f inside act refs p = .ok e) :
    ∃ pi, posInfo f p = some pi ∧
      ((callStatement prm src pi.stmt = true ∧ partMove? pi.scope pi.stmt = none ∧ e.1 = s.entry act p) ∨
        e.1 = (runMember s.fn f inside act p pi (refs.map (·.1))).next { fn := s.fn, pos := p }) := by
  unfold siteMember at h
  split at h
  · cases h
  · rename_i pi info
    refine ⟨pi, info, ?_⟩
    split at h
    · cases h
    · rename_i moves
      split at h
      · cases h
      · split at h
        · rename_i shape
          cases h
          exact .inl ⟨(Bool.and_eq_true_iff.mp shape).2, moves, rfl⟩
        · cases h
          exact .inr rfl

theorem mapM_ok_each {A B E : Type} {f : A → Except E B} :
    ∀ {l : List A}, (∀ x ∈ l, ∃ y, f x = .ok y) →
      ∃ ys, l.mapM f = .ok ys ∧ ∀ y ∈ ys, ∃ x ∈ l, f x = .ok y
  | [], _ => ⟨[], by rw [List.mapM_nil]; rfl, by simp⟩
  | x :: l, h => by
    obtain ⟨y, first⟩ := h x List.mem_cons_self
    obtain ⟨ys, more, each⟩ := mapM_ok_each fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨y :: ys, by rw [List.mapM_cons, first, more]; rfl, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, first⟩
    · obtain ⟨w, hw, eq⟩ := each z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, eq⟩

end RowReasons

open RowReasons

/-- Whether the statement at a position is a member of a run, and a call that
moves no part of a binding. -/
def SiteCode.callHeld (c : SiteCode) (fn : String) (p : SPos) : Bool :=
  c.inRun fn p && ((c.base.source.fn? fn).bind fun f => posInfo f p).any fun pi =>
    callStatement c.base.params c.base.source pi.stmt && (partMove? pi.scope pi.stmt).isNone

/-- A point of an execution of a code with sites: one of the source, the entry
or the return of a call that is a member, a point of another member of a site
of the code, or a point that launches a site with what its members are given.
-/
def SiteCode.Placed (c : SiteCode) (pt : SourcePt) : Prop :=
  match pt.caller with
  | none => True
  | some (.call _) => (pt.phase = 0 ∨ pt.returnsMember = true) ∧ c.callHeld pt.fn pt.pos = true
  | some (.member w) => c.hasMember w = true
  | some (.launch _ _ inside) => (c.siteAt pt).isSome = true ∧ ∀ w, inside = some w → c.hasMember w = true

namespace RowReasons

variable {c : SiteCode}

theorem placed_source {pt : SourcePt} (h : pt.caller = none) : c.Placed pt := by
  unfold SiteCode.Placed
  rw [h]
  exact True.intro

/-- A point of the source, or the launch of a counted loop outside any member:
what the rows of a member are made from. -/
def Bare (c : SiteCode) (pt : SourcePt) : Prop :=
  pt.caller = none ∨ ∃ range refs, pt.caller = some (.launch range refs none) ∧ (c.siteAt pt).isSome = true

theorem Bare.placed {pt : SourcePt} (h : Bare c pt) : c.Placed pt := by
  rcases h with none | ⟨_, _, role, site⟩
  · exact placed_source none
  · unfold SiteCode.Placed
    rw [role]
    exact ⟨site, fun _ no => nomatch no⟩

/-- A launch's site does not depend on the member the loop stands in. -/
theorem siteAt_inside {pt : SourcePt} {range : Option (Int × Int)} {refs : List (String × Held)}
    {inside inside' : Option MemberAt} (role : pt.caller = some (.launch range refs inside)) :
    c.siteAt { pt with caller := some (.launch range refs inside') } = c.siteAt pt := by
  unfold SiteCode.siteAt
  congr 1
  funext s
  rw [role]
  cases s.form <;> cases range <;> rfl

private theorem next_placed {w : MemberAt} (hw : c.hasMember w = true) {q : SourcePt} (h : Bare c q) :
    c.Placed (w.next q) := by
  unfold MemberAt.next
  split
  · rcases h with none | ⟨range, refs, role, site⟩
    · simp only [none]
      exact hw
    · simp only [role]
      refine ⟨?_, fun _ eq => by cases eq; exact hw⟩
      rw [siteAt_inside role]
      exact site
  · exact hw

private theorem test_fine (w : MemberAt) (own : ActId) : ∀ {t : Test}, t.Fine → (w.test own t).Fine
  | .read _ _, h => fun v => test_fine w own (h v)
  | .result _, _ => True.intro
  | .outside _, h => h

theorem control_placed {w : MemberAt} (hw : c.hasMember w = true) (own : ActId) {ctl : Control SourcePt}
    (h : ctl.Settled (Bare c)) (entries : ∀ e as dests r, ctl = .call e as dests r → c.Placed e) :
    (w.control own ctl).Settled c.Placed := by
  cases ctl with
  | goto _ | join _ | joinOne _ _ | create _ _ _ _ _ | share _ _ _ | scopeExit _ _ _ | atomicEnd _ =>
    exact next_placed hw h
  | ret _ => exact True.intro
  | call _ _ _ _ => exact ⟨entries _ _ _ _ rfl, next_placed hw h.2⟩
  | start _ _ _ _ _ => exact ⟨h.1.placed, next_placed hw h.2⟩
  | overlap ms cells next =>
    obtain ⟨members, after⟩ := h
    refine ⟨fun e he => ?_, next_placed hw after⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact next_placed hw (members x hx)
  | atomicBegin _ header _ =>
    obtain ⟨⟨words, tests⟩, after⟩ := h
    refine ⟨⟨?_, fun vs => test_fine w own (tests vs)⟩, next_placed hw after⟩
    show header.words.map _ = []
    rw [words]
    rfl
  | host _ _ _ _ _ _ => exact next_placed hw h
  | tail _ _ _ => exact Bare.placed h
  | endExecution _ _ _ _ => exact True.intro
  | close _ _ _ | input _ _ => exact h.elim

theorem isLoop_site {fn : String} {q : SPos} (h : c.isLoop fn q = true) (phase : Nat) (range : Int × Int)
    (refs : List (String × Held)) (inside : Option MemberAt) :
    (c.siteAt { fn, pos := q, phase, caller := some (.launch (some range) refs inside) }).isSome = true := by
  unfold SiteCode.isLoop at h
  obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at at_
  unfold SiteCode.siteAt
  rw [List.find?_isSome]
  refine ⟨s, hs, ?_⟩
  obtain ⟨⟨fnEq, form⟩, first⟩ := at_
  cases kind : s.form with
  | run => exact absurd kind form
  | loop | certified => simp [fnEq, first]

theorem readRefs_ends {K : Control SourcePt → Prop} {out : String → Prop} (home : String → ActId)
    {k : List (String × Held) → Row SourcePt} (rest : ∀ refs, RowEnds K out (k refs)) :
    ∀ (names : List String) (read : List (String × Held)), RowEnds K out (readRefs home names read k)
  | [], read => rest read
  | _ :: names, _ => .read _ _ fun _ => readRefs_ends home rest names _

/-- The reader's parameters give the same texts where a member's marks displace
no value. -/
theorem marking_texts (texts : ReaderTexts c.base.params c.base.source) :
    ReaderTexts c.marking.base.params c.marking.base.source :=
  ⟨texts.operation, texts.callee, texts.outcome, texts.supplied, texts.host⟩

/-- And a statement stands there as it does in the source. -/
theorem marking_stands {f : SourceFn} {pt : SourcePt} {s : Tree}
    (h : RowStands c.base.params c.base.source f pt s) :
    RowStands c.marking.base.params c.marking.base.source f pt s :=
  ⟨h.binds, h.whole, h.host, h.tail, h.objects⟩

theorem inRun_of {s : SourceSite} (hs : s ∈ c.sites) (form : s.form = .run) {p : SPos}
    (hp : p ∈ s.positions) : c.inRun s.fn p = true :=
  List.any_eq_true.mpr ⟨s, hs, by simp [form, hp]⟩

private theorem backTo_placed {inside : Option MemberAt} (held : ∀ w, inside = some w → c.hasMember w = true)
    {q : SourcePt} (h : q.caller = none) : c.Placed (backTo inside q) := by
  cases inside with
  | none => exact placed_source h
  | some w => exact next_placed (held w rfl) (.inl h)

/-- A member a launching point stands in is one of the code. -/
theorem inside_held {pt : SourcePt} (placed : c.Placed pt) :
    ∀ w, pt.inside = some w → c.hasMember w = true := by
  intro w here
  unfold SourcePt.inside at here
  unfold SiteCode.Placed at placed
  split at here
  · rename_i role
    cases here
    simpa only [role] using placed
  · rename_i role
    simp only [role] at placed
    exact placed.2 w here
  · cases here

/-- A run launches from the point its references have been read at. -/
theorem relaunch_site {s : SourceSite} {pt : SourcePt} (site : c.siteAt pt = some s) (form : s.form = .run)
    (refs : List (String × Held)) :
    (c.siteAt { pt with caller := some (.launch none refs pt.inside) }).isSome = true := by
  unfold SiteCode.siteAt
  rw [List.find?_isSome]
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true] at at_
  exact ⟨s, List.mem_of_find?_eq_some site, by simp [form, at_.1.1, at_.1.2, SiteCode.siteAt_run site form]⟩

/-- The row of a site launches it, or goes on to the point that holds what its
members are given. -/
theorem siteRow_controls {s : SourceSite} {pt : SourcePt} (site : c.siteAt pt = some s) (act : ActId) :
    RowFinishes (fun ctl => (∃ ms cells next, ctl = .overlap ms cells next) ∨
      ∃ refs, ctl = .goto { pt with caller := some (.launch none refs pt.inside) } ∧
        (c.siteAt { pt with caller := some (.launch none refs pt.inside) }).isSome = true)
      (siteRow c.base.params c.base.source s pt act) := by
  unfold siteRow
  split
  · exact .outside _
  · split
    · rename_i form
      split
      · split
        · exact .outside _
        · split
          · exact .outside _
          · exact .finish _ (.inl ⟨_, _, _, rfl⟩)
      · exact readRefs_finishes _ (fun refs => .finish _ (.inr ⟨refs, rfl, relaunch_site site form refs⟩)) _ _
    · split
      · exact .finish _ (.inl ⟨_, _, _, rfl⟩)
      · exact .outside _

theorem siteRow_ends (formed : SitesFormed c) {s : SourceSite} {pt : SourcePt} (site : c.siteAt pt = some s)
    (placed : c.Placed pt) (act : ActId) :
    RowEnds (Control.Settled c.Placed) RowFine (siteRow c.base.params c.base.source s pt act) := by
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have held := inside_held placed
  obtain ⟨f, fn, _, sound⟩ := formed s hs
  have loop : s.form ≠ .run → RowEnds (Control.Settled c.Placed) RowFine (siteRow c.base.params c.base.source s pt act) := by
    intro form
    have region : ∀ pi, c.hasMember (loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))) = true := by
      intro pi
      unfold SiteCode.hasMember loopMember
      rw [Bool.or_eq_true]
      right
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, beq_self_eq_true, Bool.true_and,
        List.dropLast_concat]
      exact List.any_eq_true.mpr ⟨s, hs, by simp [form]⟩
    have row : RowEnds (Control.Settled c.Placed) RowFine
        (match posInfo f s.first, enterWith f.body s.first 0, pt.caller with
          | some pi, some (first, _), some (.launch (some (lower, upper)) _ _) =>
            let w := loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))
            .finish (.overlap ((List.range (upper - lower).toNat).map fun (k : Nat) =>
                (w.next { fn := s.fn, pos := first.1, phase := first.2 },
                  (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lower + k))) :: (w.inputs ++ pt.refs)))
              (s.launchCells c.base.params c.base.source pt act)
              (backTo pt.inside { fn := s.fn, pos := s.first, phase := loopLaunchPhase }))
          | _, _, _ => .outside whyNormalExit) := by
      split
      · refine .finish _ ⟨fun e he => ?_, backTo_placed held rfl⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact next_placed (region _) (.inl rfl)
      · exact .outside _ (by decide +kernel)
    cases kind : s.form with
    | run => exact absurd kind form
    | loop | certified =>
      simp only [siteRow, fn, kind]
      exact row
  by_cases form : s.form = .run
  · simp only [form] at sound
    obtain ⟨ms, launch, each⟩ := mapM_ok_each (sound.2.2.1 pt.inside act pt.refs)
    simp only [siteRow, fn, form, launch]
    split
    rotate_left
    · refine readRefs_ends _ (fun refs => .finish _ ?_) _ _
      show (c.siteAt { pt with caller := some (.launch none refs pt.inside) }).isSome = true ∧
        ∀ w, pt.inside = some w → c.hasMember w = true
      exact ⟨relaunch_site site form refs, held⟩
    split
    · exact .outside _ (by decide +kernel)
    · refine .finish _ ⟨fun e he => ?_, backTo_placed held rfl⟩
      obtain ⟨p, hp, eq⟩ := each e he
      have run := inRun_of hs form hp
      obtain ⟨pi, info, ⟨called, moves, entry⟩ | entry⟩ := siteMember_entry eq
      · rw [entry]
        refine ⟨.inl rfl, ?_⟩
        show (c.inRun s.fn p && _) = true
        rw [run]
        simp only [SourceSite.entry, fn, Option.bind_some, info, Option.any_some, called, moves, Option.isNone_none, Bool.and_self]
      · rw [entry]
        refine next_placed ?_ (.inl rfl)
        show (c.inRun s.fn p || _) = true
        rw [run, Bool.true_or]
  · exact loop form

/-- The row of a formed site, at a point that holds what its members are given,
launches it. -/
theorem siteRow_launched (formed : SitesFormed c) {s : SourceSite} {pt : SourcePt} (site : c.siteAt pt = some s)
    {range : Option (Int × Int)} {refs : List (String × Held)} {inside : Option MemberAt}
    (role : pt.caller = some (.launch range refs inside)) (act : ActId) :
    ∃ ms cells next, siteRow c.base.params c.base.source s pt act = .finish (.overlap ms cells next) := by
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have at_ := List.find?_some site
  obtain ⟨f, fn, _, sound⟩ := formed s hs
  have loop : s.form ≠ .run → (∃ pi, posInfo f s.first = some pi ∧ pi.stmt.prod = "for_stmt" ∧
      (enterWith f.body s.first 0).isSome = true) →
      ∃ ms cells next, siteRow c.base.params c.base.source s pt act = .finish (.overlap ms cells next) := by
    rintro form ⟨pi, info, _, body⟩
    obtain ⟨⟨first, passed⟩, into⟩ := Option.isSome_iff_exists.mp body
    cases range with
    | none =>
      cases kind : s.form with
      | run => exact absurd kind form
      | loop | certified => simp [kind, role] at at_
    | some r =>
      obtain ⟨lower, upper⟩ := r
      cases kind : s.form with
      | run => exact absurd kind form
      | loop | certified =>
        simp only [siteRow, fn, kind, info, into, role]
        exact ⟨_, _, _, rfl⟩
  cases kind : s.form with
  | run =>
    simp only [kind] at sound
    obtain ⟨_, _, entries, last⟩ := sound
    obtain ⟨ms, launch, _⟩ := mapM_ok_each (entries pt.inside act pt.refs)
    have ready : s.ready f pt = true := by
      unfold SourceSite.ready
      rw [role]
    cases final : s.positions.getLast? with
    | none =>
      rw [final] at last
      cases last
    | some p =>
      cases next : followingWith f.body p with
      | none =>
        rw [final, Option.bind_some, next] at last
        cases last
      | some r =>
        simp only [siteRow, fn, kind, ready, launch, final, next, Option.bind_some, Option.map_some, ↓reduceIte]
        exact ⟨_, _, _, rfl⟩
  | loop | certified =>
    simp only [kind] at sound
    exact loop (by rw [kind]; exact nofun) sound

end RowReasons

theorem SiteCode.entry_caller (c : SiteCode) : (Code.entry c : SourcePt).caller = none := by
  show c.base.source.entryPt.caller = none
  unfold Source.entryPt
  split
  · exact entryWith_caller _
  · rfl

theorem SiteCode.entry_placed (c : SiteCode) : c.Placed (Code.entry c) :=
  placed_source c.entry_caller

end Kernel

