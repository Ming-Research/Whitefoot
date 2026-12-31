import Fixtures.MemberCopies
import Fixtures.PendingRealizes
import Fixtures.PendingRun
import Whitefoot.ConcurrencyProof.StepsPass

/-! # The launches of the pending case

The execution launches three sites: `main`'s declarations, the loop, and the
call beside the assignment in the first iteration. The views the source gives
those points are read here at the launches the execution makes: which members
overlap, which places the judgment separates, and the values their offsets have.
Nothing here asks whether a place was accessed. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] SourceNaming.naming

abbrev shown (pt : SourcePt) : SiteView SitePlace := termCode.code.launchView pt
abbrev judgesOfCase : Judges SitePlace := termCode.code.judges
abbrev reader : SoloReader termCode.code.base.source := memberReads termCode.code.base.params termCode.code.base.source
noncomputable abbrev view : LaunchReading SourcePt SitePlace String := siteReading termCode env

/-- The turns that launch a site. -/
def launches : List Nat := [0, 9, 11]

/-- The three launch points, each with the number of its members. -/
def launchPts : List (SourcePt × Nat) := launches.filterMap fun j => (head (ms j) (who j)).map fun g => (g.point, 2)

def uncertified : SiteView SitePlace → Bool
  | .certified _ => false
  | _ => true

/-- A view that accumulates no cell, of a site of the given size. -/
def viewOk (v : SiteView SitePlace) (n : Nat) : Bool :=
  v.fitsLaunch true n && uncertified v && v.footMembers.all fun m => m.accesses.all fun u => u.use.cell?.isNone

theorem views_ok : ∀ e ∈ launchPts, viewOk (shown e.1) e.2 = true := by decide +kernel
theorem views_permit : ∀ e ∈ launchPts, (shown e.1).permits judgesOfCase = true := by decide +kernel

theorem view_acc {v : SiteView SitePlace} {n : Nat} (ok : viewOk v n = true) (i : Nat) : v.acc judgesOfCase i = none := by
  unfold viewOk at ok
  simp only [Bool.and_eq_true] at ok
  have cells : ∀ m ∈ v.footMembers, ∀ u ∈ m.accesses, u.use.cell? = none := fun m hm u hu =>
    Option.isNone_iff_eq_none.mp (List.all_eq_true.mp (List.all_eq_true.mp ok.2 m hm) u hu)
  have none_ : ∀ (serves : Serves) (l : List (Member SitePlace)), (∀ m ∈ l, m ∈ v.footMembers) →
      judgesOfCase.accOf serves l i = none := by
    intro serves l all
    refine cellAcc_none fun u hu => ?_
    obtain ⟨m, hm, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    rw [cells m (all m hm) a ha]
    exact fun h => by cases h
  cases v with
  | run l => exact none_ _ _ fun _ h => h
  | loop m => exact none_ _ _ fun _ h => h
  | certified l => cases ok.1.2

/-! ## The machines on the way -/

/-- How the row at the head of a strand ends. -/
def rowEnd (m : Machine SourcePt) (st : Strand SourcePt) (f : Frame SourcePt) : Option (Control SourcePt) :=
  match execRow st.reach (Code.rowAt termCode f.point f.act) m.store [] with
  | .ok _ _ ctl => some ctl
  | _ => none

/-- A control that waits for nothing, and launches one of the three sites, or
none. -/
def endOk (f : Frame SourcePt) : Control SourcePt → Bool
  | .overlap members cells _ => cells.isEmpty && launchPts.contains (f.point, members.length)
  | ctl => !ctl.waits

def strandOk (m : Machine SourcePt) (st : Strand SourcePt) : Bool :=
  match st.mode, st.frames with
  | .run, f :: _ => (rowEnd m st f).all (endOk f)
  | _, _ => true

/-- An event that is of no cell of one word. -/
def eventOk (m : Machine SourcePt) (e : Event) : Bool :=
  match e.kind with
  | .create o => !(m.obj? o).any (·.kind == .word)
  | .access a => !a.shared
  | _ => true

def viewNode (m : Machine SourcePt) : Bool :=
  decide (m.strands.map (·.id)).Nodup && m.strands.all (strandOk m) && m.trace.toList.all (eventOk m)

theorem led_views : FiniteRun.leads termCode env (ms 16).trace.toList viewNode 40 (Machine.start termCode) = true := by
  decide +kernel

structure ViewFacts (m : Machine SourcePt) : Prop where
  ids : (m.strands.map (·.id)).Nodup
  rows : ∀ st ∈ m.strands, strandOk m st = true
  events : ∀ e ∈ m.trace.toList, eventOk m e = true

theorem view_facts {m : Machine SourcePt} (start : Reaches termCode env (Machine.start termCode) m)
    (rest : Reaches termCode env m (ms 16)) : ViewFacts m := by
  have h := FiniteRun.node_at led_views start rest
  unfold viewNode at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, List.all_eq_true.mp h.1.2, List.all_eq_true.mp h.2⟩

theorem row_end {m : Machine SourcePt} (F : ViewFacts m) {st : Strand SourcePt} {f : Frame SourcePt}
    {callers : List (Frame SourcePt)} {s' : Store} {accs : List RowEvent} {ctl : Control SourcePt}
    (mem : st ∈ m.strands) (mode : st.mode = .run) (frames : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt termCode f.point f.act) m.store [] = .ok s' accs ctl) : endOk f ctl = true := by
  have ok := F.rows st mem
  unfold strandOk at ok
  rw [mode, frames] at ok
  have ok : (rowEnd m st f).all (endOk f) = true := ok
  unfold rowEnd at ok
  rw [row] at ok
  exact ok

/-- A launch on the way is of one of the three sites, and names no cell. -/
theorem site_known {m : Machine SourcePt} (start : Reaches termCode env (Machine.start termCode) m)
    (rest : Reaches termCode env m (ms 16)) {st : Strand SourcePt} {f : Frame SourcePt}
    {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (site : AtSite termCode m st f members cells next) : cells = [] ∧ (f.point, members.length) ∈ launchPts := by
  obtain ⟨look, _, mode, ⟨callers, frames⟩, _, _, row⟩ := site
  have ok := row_end (view_facts start rest) (List.mem_of_find?_eq_some look) mode frames row
  obtain ⟨none_, mem⟩ := Bool.and_eq_true_iff.mp (show (cells.isEmpty && launchPts.contains (f.point, members.length)) = true from ok)
  exact ⟨List.isEmpty_iff.mp none_, List.contains_iff_mem.mp mem⟩

theorem fits_views : LaunchesFitIn termCode judgesOfCase (viewsAt termCode shown (ms 16))
    (denotesAt termCode env (launchDenotes view) (ms 16)) env (ms 16) := by
  intro m₀ st f callers s' accs members cells next pass mem mode pending frames row
  have site : AtSite termCode m₀ st f members cells next :=
    ⟨strand?_of_nodup (view_facts pass.1 pass.2).ids mem, pending, mode, ⟨callers, frames⟩, s', accs, row⟩
  obtain ⟨rfl, listed⟩ := site_known pass.1 pass.2 site
  have ok := views_ok _ listed
  rw [LaunchViews.viewsAt_atSite (c := termCode) (siteCode_sitesAnyStore termCode.code) shown pass.1 pass.2 site]
  refine ⟨?_, fun i => by rw [view_acc ok i]; rfl, fun i cl found => by cases i <;> cases found⟩
  have both := ok
  unfold viewOk at both
  simp only [Bool.and_eq_true] at both
  exact both.1.1

theorem waits_views : WaitsInViewIn termCode judgesOfCase (viewsAt termCode shown (ms 16)) env (ms 16) := by
  constructor
  · intro m₀ st f callers s' accs ctl y k pass mem mode _ frames row waits _ _
    have ok := row_end (view_facts pass.1 pass.2) mem mode frames row
    have no : ctl.waits = false := by
      cases ctl <;> first
        | rfl
        | exact (Bool.not_eq_true' _).mp ok
    rw [no] at waits
    cases waits
  · intro n pass
    have F := view_facts pass.1 pass.2
    refine List.all_eq_true.mpr fun e he => ?_
    have ok := F.events e he
    unfold eventOk at ok
    cases kind : e.kind <;> rw [kind] at ok <;> simp_all

theorem permitted_views : PermittedChoice judgesOfCase (viewsAt termCode shown (ms 16)) env := by
  intro o n _
  unfold viewsAt
  split
  · rename_i pt found
    obtain ⟨m₀, st, f, members, cells, next, start, path, site, _, _, point⟩ :=
      LaunchViews.sitePoint_site (reached (Nat.le_refl _)) found
    rw [← point]
    exact views_permit _ (site_known start path site).2
  · simp [SiteView.permits, Judges.runPermits]

theorem endpoint : MemberEndpoint termCode env judgesOfCase view (ms 16) :=
  ⟨⟨fits_views, waits_views⟩, copies, permitted_views⟩

/-! ## The cut -/

theorem race_free : races (ms 15).trace = false := by decide +kernel

theorem cut : TraceCut (ms 16) (ms 15).trace [2, 1] :=
  traceCut (src := .strand [2, 1]) (reached (by decide)) (fun h => absurd (race_free.symm.trans h) (by decide))
    (FiniteRun.along_spec (k := 0) taken 15 (Nat.zero_le _) (by decide)).1

/-! ## What each launch begins -/

/-- The strand of each member. -/
def strandOf (j k : Nat) : StrandId := if j = 0 then [k] else if j = 9 then [k + 2] else [2, k]

/-- The value of the loop's index in each member. -/
def numbers (j k : Nat) : Nat := if j = 9 then k else 0

def turnOk (j : Nat) : Bool := (ms j).strands.all fun st => match st.mode, st.frames with
  | .run, f :: _ => match rowEnd (ms j) st f with
    | some (.overlap ..) => launches.contains j && st.id == who j
    | _ => true
  | _, _ => true

theorem turns_ok : ∀ j < 16, turnOk j = true := by decide +kernel

theorem site_turn {j : Nat} (lt : j < 16) {st : Strand SourcePt} {g : Frame SourcePt}
    {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (site : AtSite termCode (ms j) st g members cells next) :
    j ∈ launches ∧ st.id = who j ∧ head (ms j) (who j) = some g := by
  obtain ⟨look, _, mode, ⟨callers, frames⟩, _, _, row⟩ := site
  have ok := List.all_eq_true.mp (turns_ok j lt) st (List.mem_of_find?_eq_some look)
  have here : rowEnd (ms j) st g = some (.overlap members cells next) := by
    unfold rowEnd
    rw [row]
  simp only [mode, frames, here, Bool.and_eq_true] at ok
  have id := eq_of_beq ok.2
  refine ⟨List.contains_iff_mem.mp ok.1, id, ?_⟩
  unfold head
  rw [← id, look]
  show st.frames.head? = some g
  rw [frames]
  rfl

def startsOk (j : Nat) : Bool := match head (ms j) (who j) with
  | none => false
  | some g => ((ms j).strands.all fun st => match st.frames.head? with
      | none => true
      | some f => !(f.act == g.act) || st.id == who j) &&
    (ms (j + 1)).members.all fun x => (ms j).members.contains x ||
      (decide (x.2.index < 2) && x.1 == strandOf j x.2.index)

theorem starts_ok : ∀ j ∈ launches, startsOk j = true := by decide +kernel
theorem launch_lt : ∀ j ∈ launches, j < 16 := by decide

theorem member_starts {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g)
    {k : Nat} {y : StrandId} {start : Machine SourcePt} (h : MemberStarts termCode env (ms j) g k y start) :
    start = ms (j + 1) ∧ k < 2 ∧ y = strandOf j k := by
  have ok := starts_ok j mem
  unfold startsOk at ok
  rw [at_] at ok
  obtain ⟨only, new⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨st, look, first, step⟩, key, listed, fresh, _, rfl⟩ := h
  have one := List.all_eq_true.mp only st (List.mem_of_find?_eq_some look)
  rw [first] at one
  have one : (!(g.act == g.act) || st.id == who j) = true := one
  rw [beq_self_eq_true, Bool.not_true, Bool.false_or] at one
  rw [eq_of_beq one] at step
  have next := (FiniteRun.along_spec (k := 0) taken j (Nat.zero_le _) (by have := launch_lt j mem; omega)).1
  obtain rfl : start = ms (j + 1) := Option.some.inj (step.symm.trans next)
  have two := List.all_eq_true.mp new (y, key) listed
  rcases Bool.or_eq_true_iff.mp two with old | two
  · exact (fresh (List.contains_iff_mem.mp old)).elim
  · obtain ⟨lt, id⟩ := Bool.and_eq_true_iff.mp two
    exact ⟨rfl, of_decide_eq_true lt, eq_of_beq id⟩

/-- A launch of the execution, with what its turn is. -/
theorem launch_starts {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt} {y : StrandId}
    {k : MemberKey} {p : Nat} (run : RunTo termCode env ms p)
    (L : MemberLaunch termCode env ms p j st g members cells next y k) :
    MemberStarts termCode env (ms j) g k.index y (ms (j + 1)) := by
  obtain ⟨b, _, starts_, post, pre, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  obtain ⟨_, _, taken, _, _, fresh, mem⟩ := starts_
  rw [pre] at fresh
  rw [post] at mem
  obtain ⟨_, frames⟩ := L.site.2.2.2.1
  exact ⟨⟨st, L.site.1, by rw [frames]; rfl, L.begins.begins.step⟩, k, mem, fresh, taken, rfl⟩

/-! ## The values of the offsets -/

/-- Follow a member alone to its end: wherever it stands at the statement of a
place, each offset of the place was read, and had the value `n`. -/
def followed (y : StrandId) (q : SitePlace) (n : Nat) : Nat → Machine SourcePt → List (Option Nat) → Bool
  | 0, _, _ => false
  | fuel + 1, u, seen => (!standsAt y q.fn q.here u || seen == q.offsets.map fun _ => some n) &&
      match stepBy termCode env.solo u y with
      | none => true
      | some u' => followed y q n fuel u' (seenAt y q.fn q.offsets u' seen)

theorem followed_seen {y : StrandId} {q : SitePlace} {n : Nat} {start : Machine SourcePt} {initial : Ledger}
    {fuel : Nat} (ok : followed y q n fuel start (seenAt y q.fn q.offsets start []) = true)
    {u : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger}
    (h : OffsetsSeen termCode env y q.fn q.offsets start initial u seen L) :
    ∃ fuel, followed y q n fuel u seen = true := by
  induction h with
  | start => exact ⟨fuel, ok⟩
  | step _ step ih =>
    obtain ⟨fuel, ok⟩ := ih
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      unfold followed at ok
      rw [step] at ok
      exact ⟨fuel, (Bool.and_eq_true_iff.mp ok).2⟩

/-- A place has no offset, or one, which its member reads as `numbers` says. -/
def offsetsOk (j k : Nat) (q : SitePlace) : Bool := q.offsets.isEmpty ||
  (q.offsets.length == 1 && q.offsets.all SiteOffset.isRead &&
    followed (strandOf j k) q (numbers j k) 60 (ms (j + 1)) (seenAt (strandOf j k) q.fn q.offsets (ms (j + 1)) []))

theorem value_known {j k : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g)
    {q : SitePlace} (ok : offsetsOk j k q = true) {v : Valuation} (h : SiteValue termCode env (ms j) g k q v) :
    q.offsets.length ≤ 1 ∧ (q.offsets.length = 1 → v (.at 0) = numbers j k) := by
  unfold offsetsOk at ok
  rcases Bool.or_eq_true_iff.mp ok with none_ | ok
  · rw [List.isEmpty_iff.mp none_]
    exact ⟨Nat.zero_le _, fun e => by cases e⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨one, reads⟩, ok⟩ := ok
  refine ⟨Nat.le_of_eq one, fun _ => ?_⟩
  obtain ⟨_, y, start, u, seen, starts_, L, trace, stands, read⟩ := h
  obtain ⟨rfl, _, rfl⟩ := member_starts mem at_ starts_
  obtain ⟨fuel, ok⟩ := followed_seen ok trace
  cases fuel with
  | zero => cases ok
  | succ fuel =>
    unfold followed at ok
    have here := (Bool.and_eq_true_iff.mp ok).1
    rw [stands, Bool.not_true, Bool.false_or] at here
    obtain ⟨o, eq⟩ := List.length_eq_one_iff.mp one
    have isRead : o.isRead = true := List.all_eq_true.mp reads o (by rw [eq]; exact List.mem_singleton.mpr rfl)
    have get : q.offsets[0]? = some o := by rw [eq]; rfl
    have last := read 0 o get (by cases o <;> first | exact isRead | cases isRead)
    rw [memberOffset, ite_eq_left isRead, eq_of_beq here, eq] at last
    exact (Option.some.inj last).symm

/-! ## The questions about two places -/

/-- The value of a symbol of two sides, where the side has an offset. -/
def known_ (m n : Nat) (p q : SitePlace) : Sym → Option Nat
  | .at 0 => if p.offsets.length = 1 then some m else none
  | .at 1 => if q.offsets.length = 1 then some n else none
  | _ => none

/-- A question whose answer the known values give. -/
def told (m n : Nat) (p q : SitePlace) : Query String → Bool
  | .le a b => a == b || ((known_ m n p q a).any fun x => (known_ m n p q b).any fun y => decide (x ≤ y))
  | .lt a b => (known_ m n p q a).any fun x => (known_ m n p q b).any fun y => decide (x < y)
  | .ne a b => (known_ m n p q a).any fun x => (known_ m n p q b).any fun y => x != y
  | _ => false

def queries : List (Query String) := [0, 1].flatMap fun a => [0, 1].flatMap fun b =>
  [.ne (.at a) (.at b), .lt (.at a) (.at b), .le (.at a) (.at b)]

theorem told_holds {m n : Nat} {p q : SitePlace} {v v' : Valuation} (first : p.offsets.length = 1 → v (.at 0) = m)
    (second : q.offsets.length = 1 → v' (.at 0) = n) {x : Query String} (h : told m n p q x = true)
    (tc : TypeCells String) (st : Store) (act : ActId) : x.holds tc (joinSides v v') st act = true := by
  have value : ∀ {a : Sym} {c : Nat}, known_ m n p q a = some c → joinSides v v' a = c := by
    intro a c eq
    unfold known_ at eq
    split at eq
    · split at eq
      · rename_i one
        cases eq
        exact first one
      · cases eq
    · split at eq
      · rename_i one
        cases eq
        exact second one
      · cases eq
    · cases eq
  have both : ∀ {a b : Sym} {f : Nat → Nat → Bool},
      ((known_ m n p q a).any fun x => (known_ m n p q b).any fun y => f x y) = true →
        f (joinSides v v' a) (joinSides v v' b) = true := by
    intro a b f h
    obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).mp h
    obtain ⟨y, hy, h⟩ := (Option.any_eq_true _ _).mp h
    rw [value hx, value hy]
    exact h
  cases x with
  | ne a b => exact both (f := fun x y => x != y) h
  | lt a b => exact both (f := fun x y => decide (x < y)) h
  | le a b =>
    rcases Bool.or_eq_true_iff.mp h with same | h
    · rw [eq_of_beq same]
      exact decide_eq_true (Nat.le_refl _)
    · exact both (f := fun x y => decide (x ≤ y)) h
  | _ => cases h

theorem symbol_known {p q : SitePlace} (hp : p.offsets.length ≤ 1) (hq : q.offsets.length ≤ 1) {a : Sym} {t : Term}
    (h : offsetTerm p q a = some t) : a = .at 0 ∨ a = .at 1 := by
  cases a with
  | header => cases h
  | «at» n =>
    obtain ⟨o, get, _⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp get
    have small : n / 2 < 1 := by
      split at lt <;> omega
    match n, small with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr rfl
    | n + 2, small => omega

/-- Two places with one offset at most are asked a question of the list. -/
theorem query_known {ask : Option (List Stated)} {p q : SitePlace} (hp : p.offsets.length ≤ 1)
    (hq : q.offsets.length ≤ 1) {x : Query String} (plain : x.isApart = false)
    (h : siteAnswers reader ask p q x = true) : x ∈ queries := by
  have pair : ∀ (op : Cmp) (a b : Sym) (f : Rel → Bool), (questionRel.pair p q op a b).any f = true →
      (a = .at 0 ∨ a = .at 1) ∧ (b = .at 0 ∨ b = .at 1) := by
    intro op a b f h
    unfold questionRel.pair at h
    split at h
    · rename_i s t hs ht
      exact ⟨symbol_known hp hq hs, symbol_known hp hq ht⟩
    · cases h
  unfold siteAnswers answersIn answered at h
  cases x with
  | ne a b => rcases pair _ _ _ _ h with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
  | lt a b => rcases pair _ _ _ _ h with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
  | le a b => rcases pair _ _ _ _ h with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
  | apart => cases plain
  | _ => cases h

/-! ## The pairs each launch compares -/

/-- Whether two paths of plain steps start at places of different roots. -/
def startApart (st : Store) (act : ActId) (ps : RPlace String × RPlace String) : Bool :=
  ps.1.steps.all Kernel.isPlain && ps.2.steps.all Kernel.isPlain && match rootSel st act ps.1.root, rootSel st act ps.2.root with
    | some (.one P), some (.one Q) => P.root != Q.root
    | _, _ => false

theorem start_apart {st : Store} {act : ActId} {ps : RPlace String × RPlace String} (h : startApart st act ps = true)
    (v : Valuation) : (Query.apart ps.1 ps.2).holds siteCells v st act = true := by
  unfold startApart at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨one, two⟩, roots⟩ := h
  split at roots
  · rename_i P Q hP hQ
    have ne : P.root ≠ Q.root := bne_iff_ne.mp roots
    have left : ∀ x, concretize siteCells v st act ps.1 = some x → ∃ q : Place, x = .one q ∧ q.root = P.root :=
      fun x h => ⟨_, concretize_plain one hP h, rfl⟩
    have right : ∀ x, concretize siteCells v st act ps.2 = some x → ∃ q : Place, x = .one q ∧ q.root = Q.root :=
      fun x h => ⟨_, concretize_plain two hQ h, rfl⟩
    unfold Query.holds
    cases hx : concretize siteCells v st act ps.1 with
    | none =>
      cases hy : concretize siteCells v st act ps.2 with
      | none => rfl
      | some y =>
        obtain ⟨q, rfl, _⟩ := right y hy
        simp
    | some x =>
      obtain ⟨p, rfl, hp⟩ := left x hx
      cases hy : concretize siteCells v st act ps.2 with
      | none => simp [Sel.base?]
      | some y =>
        obtain ⟨q, rfl, hq⟩ := right y hy
        have off : p.overlaps q = false := Bool.eq_false_iff.mpr fun ov =>
          ne (hp.symm.trans ((StepsPass.overlap_root ov).trans hq))
        simp [Sel.base?, Sel.reach, off]
  · cases roots

/-- What is asked of two places of different members, where the judgment
separates them. -/
def pairOk (j k k' : Nat) (g : Frame SourcePt) (p q : SitePlace) : Bool :=
  let a := p.loc.mapSyms (siteSide [] false)
  let b := q.loc.mapSyms (siteSide [] true)
  let ps := comparedPaths a b
  let wide := comparedPaths (p.loc.duringCall.mapSyms (siteSide [] false)) (q.loc.duringCall.mapSyms (siteSide [] true))
  judgesOfCase.separate p q != .proved || (!siteNever reader none p q && (termCode.code.same p q).isEmpty &&
    (queries.all fun x => !siteAnswers reader none p q x || told (numbers j k) (numbers j k') p q x) &&
    judgeLoc cellsOf (siteAnswers reader none p q) a b == .disjoint &&
    (!rowSeparates termCode.code.base.source p q || (startApart (launchStore (ms j) g) g.act ps &&
      startApart (launchStore (ms j) g) g.act wide &&
      match real.site g.point with
      | none => false
      | some (fn, i) => (prog.fn? fn).any fun f => rowApart f.boundary (real.states fn i) ps.1 ps.2)))

def placesOf (g : Frame SourcePt) (k : Nat) : List SitePlace :=
  (((shown g.point).member k).accesses.filterMap (·.place)).eraseDups

def launchOk (j : Nat) : Bool := match head (ms j) (who j) with
  | none => false
  | some g => !inAtomicBody termCode.code.base.source g.point && heldWellFormed (launchStore (ms j) g) g.act &&
    [0, 1].all fun k => (placesOf g k).all fun p => offsetsOk j k p &&
      [0, 1].all fun k' => k == k' || (placesOf g k').all (pairOk j k k' g p)

-- TEMPORARY
#eval show IO Unit from do
  for j in launches do
    let some g := head (ms j) (who j) | IO.println s!"no head {j}"
    IO.println s!"{j}: atomic {inAtomicBody termCode.code.base.source g.point} formed {heldWellFormed (launchStore (ms j) g) g.act}"
    for k in [0, 1] do
      for p in placesOf g k do
        unless offsetsOk j k p do IO.println s!"  offsets {j} {k} {repr p.place} {repr p.offsets} {p.here}"
        for k' in [0, 1] do
          if k == k' then continue
          for q in placesOf g k' do
            unless pairOk j k k' g p q do
              IO.println s!"  pair {j} {k} {repr p.place} {k'} {repr q.place} never {siteNever reader none p q} row {rowSeparates termCode.code.base.source p q} told {(queries.filter fun x => siteAnswers reader none p q x && !told (numbers j k) (numbers j k') p q x).map repr}"

set_option maxHeartbeats 0 in
theorem launches_ok : ∀ j ∈ launches, launchOk j = true := by decide +kernel

structure LaunchFacts (j : Nat) (g : Frame SourcePt) : Prop where
  outside : inAtomicBody termCode.code.base.source g.point = false
  formed : heldWellFormed (launchStore (ms j) g) g.act = true
  offsets : ∀ k < 2, ∀ p, (shown g.point).Lists k p → offsetsOk j k p = true
  pairs : ∀ k < 2, ∀ k' < 2, k ≠ k' → ∀ p q, (shown g.point).Lists k p → (shown g.point).Lists k' q →
    pairOk j k k' g p q = true

theorem places_of {g : Frame SourcePt} {k : Nat} {p : SitePlace} (h : (shown g.point).Lists k p) : p ∈ placesOf g k := by
  obtain ⟨u, mem, place⟩ := h
  exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨u, mem, place⟩)

theorem launch_facts {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g) :
    LaunchFacts j g := by
  have ok := launches_ok j mem
  unfold launchOk at ok
  rw [at_] at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨outside, formed⟩, all⟩ := ok
  have member : ∀ k < 2, k ∈ [0, 1] := by decide
  have one : ∀ k < 2, ∀ p, (shown g.point).Lists k p → _ := fun k lt p h =>
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp all k (member k lt)) p (places_of h))
  refine ⟨outside, formed, fun k lt p h => (one k lt p h).1, fun k lt k' lt' ne p q hp hq => ?_⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (one k lt p hp).2 k' (member k' lt')) with same | ok
  · exact absurd (eq_of_beq same) ne
  · exact List.all_eq_true.mp ok q (places_of hq)

/-- What a pair the judgment separates at a launch is. -/
structure PairFacts (j k k' : Nat) (g : Frame SourcePt) (p q : SitePlace) (v v' : Valuation) : Prop where
  never : siteNever reader none p q = false
  same : termCode.code.same p q = []
  answers : ∀ x : Query String, x.isApart = false → siteAnswers reader none p q x = true →
    ∀ (tc : TypeCells String) (st : Store) (act : ActId), x.holds tc (joinSides v v') st act = true
  judged : judgeLoc cellsOf (siteAnswers reader none p q) (p.loc.mapSyms (siteSide [] false))
    (q.loc.mapSyms (siteSide [] true)) = .disjoint
  apart : rowSeparates termCode.code.base.source p q = true →
    (∀ wide : Bool, startApart (launchStore (ms j) g) g.act
      (comparedPaths ((if wide then p.loc.duringCall else p.loc).mapSyms (siteSide [] false))
        ((if wide then q.loc.duringCall else q.loc).mapSyms (siteSide [] true))) = true) ∧
    ∀ fn i f b, AtNode prog real g.point fn i f b →
      rowApart f.boundary (real.states fn i)
        (comparedPaths (p.loc.mapSyms (siteSide [] false)) (q.loc.mapSyms (siteSide [] true))).1
        (comparedPaths (p.loc.mapSyms (siteSide [] false)) (q.loc.mapSyms (siteSide [] true))).2 = true

theorem pair_facts {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g)
    {p q : SitePlace} {ask : Option (List Stated)} {l l' : Loc String} {v v' : Valuation}
    (h : view.Compared judgesOfCase (ms j) g p q ask l l' v v') :
    ask = none ∧ l = p.loc ∧ l' = q.loc ∧ ∃ k k', PairFacts j k k' g p q v v' := by
  obtain ⟨k, k', ⟨ne, first, second, asked, hl, hl'⟩, value, value'⟩ := h
  have F := launch_facts mem at_
  have in_ : ∀ {k : Nat} {q : SitePlace} {v : Valuation}, SiteValue termCode env (ms j) g k q v → k < 2 := by
    intro k q v h
    obtain ⟨_, _, _, _, _, starts_, _⟩ := h
    exact (member_starts mem at_ starts_).2.1
  have lt := in_ value
  have lt' := in_ value'
  have none_ : ask = none := by
    cases ask with
    | none => rfl
    | some rels =>
      obtain ⟨_, c, _, cert, _⟩ := asked
      have point : (g.point, 2) ∈ launchPts := List.mem_filterMap.mpr ⟨j, mem, by rw [at_]; rfl⟩
      have ok := views_ok _ point
      unfold viewOk at ok
      simp only [Bool.and_eq_true] at ok
      have cert : shown g.point = .certified c := cert
      have no := ok.1.2
      rw [cert] at no
      cases no
  subst none_
  have sep : judgesOfCase.separate p q = .proved := asked
  obtain ⟨small, num⟩ := value_known mem at_ (F.offsets k lt p first) value
  obtain ⟨small', num'⟩ := value_known mem at_ (F.offsets k' lt' q second) value'
  have ok := F.pairs k lt k' lt' ne p q first second
  unfold pairOk at ok
  simp only [sep, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨never, same⟩, answers⟩, judged⟩, row⟩ := ok
  refine ⟨rfl, (Option.some.inj hl).symm, (Option.some.inj hl').symm, k, k', never, List.isEmpty_iff.mp same,
    fun x plain yes tc st act => ?_, eq_of_beq judged, fun sepRow => ?_⟩
  · have one := List.all_eq_true.mp answers x (query_known small small' plain yes)
    rw [yes, Bool.not_true, Bool.false_or] at one
    exact told_holds num num' one tc st act
  · rw [sepRow, Bool.not_true, Bool.false_or] at row
    simp only [Bool.and_eq_true] at row
    obtain ⟨⟨near, far⟩, rowed⟩ := row
    refine ⟨fun wide => by cases wide; exact near; exact far, fun fn i f b node => ?_⟩
    rw [node.site] at rowed
    obtain ⟨f', hf, rowed⟩ := (Option.any_eq_true _ _).mp rowed
    obtain rfl := Option.some.inj (hf.symm.trans node.fn)
    exact rowed

/-! ## The facts of a launch -/

theorem store_is {j : Nat} {g : Frame SourcePt} (outside : inAtomicBody termCode.code.base.source g.point = false) :
    view.store (ms j) g = launchStore (ms j) g := by
  change siteStore termCode.code.base.source _ (ms j) g = _
  simp [siteStore, outside]

theorem view_launch {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g) :
    LaunchFactsHoldAt judgesOfCase view (ms j) g := by
  have F := launch_facts mem at_
  refine siteCode_launchFactsAt (fun p q ask l l' v v' compared => ?_) (fun p q ask l l' v v' compared row _ _ wide => ?_)
    F.formed
  · obtain ⟨rfl, rfl, rfl, k, k', H⟩ := pair_facts mem at_ compared
    refine ⟨fun x plain yes => H.answers x plain yes _ _ _, fun i i' found => ?_, H.never⟩
    rw [H.same] at found
    cases found
  · obtain ⟨rfl, rfl, rfl, k, k', H⟩ := pair_facts mem at_ compared
    have ok := (H.apart row).1 wide
    dsimp only
    rw [H.same]
    show Query.holds siteCells _ (view.store (ms j) g) g.act _ = true
    rw [store_is F.outside]
    exact start_apart ok _

theorem launch_supply : RunLaunchFacts termCode env judgesOfCase view ms 16 where
  cells j lt _ st g members cells next site _ i cl found := by
    obtain ⟨rfl, _⟩ := site_known (reached (Nat.le_of_lt lt)) (FiniteRun.onward run_to (Nat.le_of_lt lt) (Nat.le_refl _)) site
    cases i <;> cases found
  facts j g lt launch := by
    obtain ⟨st, members, cells, next, site⟩ := launch.site
    obtain ⟨mem, _, at_⟩ := site_turn lt site
    exact view_launch mem at_

section
attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

theorem comparison {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g) :
    ComparisonAt prog real judgesOfCase view (ms j) g := by
  intro fn i f b node p q ask l l' v v' compared
  obtain ⟨rfl, rfl, rfl, k, k', H⟩ := pair_facts mem at_ compared
  have side : view.side p q = siteSide [] := by
    show siteSide (termCode.code.same p q) = _
    rw [H.same]
  dsimp only
  rw [side]
  refine ⟨fun _ => H.judged, fun x plain yes _ => H.answers x plain yes _ _ _, fun yes => (H.apart yes).2 fn i f b node,
    fun mode cv name ts cover _ res => ?_⟩
  have whole : ∀ f ∈ prog, (comparedCovers f.boundary).all (fun c => c.2.steps.isEmpty) = true := by decide +kernel
  have empty : cv.steps = [] := List.isEmpty_iff.mp
    (List.all_eq_true.mp (whole f (List.mem_of_find?_eq_some node.fn)) _ cover)
  have eq := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed cv = _ from res)).2
  have steps : ts = cv.steps.map placed := congrArg RPlace.steps (Loc.path.inj eq)
  rw [steps, empty]
  rfl

end

end MemberProbe.CopyCases.Pending
