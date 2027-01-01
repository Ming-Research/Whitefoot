import Fixtures.MemberProbe.Programs
import Fixtures.SiteViews
import Fixtures.EntryStartTesting
import Whitefoot.ConcurrencyProof.EntryRoutes
import Whitefoot.ConcurrencyProof.StrandSteps
import Whitefoot.WalkChoice
import Whitefoot.PremiseFormsProof
import Whitefoot.RowPlaceParts

/-! # Two conditions on a source under which rows name their own places

`RowsStayLocalIn` asks that a row names only places of its own frame, or places
the references its frame holds lead to. The rows of the construct table keep
to this where two things hold of the source and its sites, and each program
here breaks one of them:

- no reference names a reference variable, which [REF-1] refuses. A row that
  follows such a reference in a callee reads the caller's variable and reaches
  what it leads to, which no binding of the callee selects;
- no member of a site binds a reference variable that a later member names. A
  call launched outside any member reads the variable in the launching
  activation, and its own frame holds the value from before the launch. The
  judgment permits no such site, so only one written by hand has it, and
  `SitesFormed` alone admits it.

Each stands beside a program that differs in the broken part alone. -/

namespace RowPlaces

open Kernel DerivedSites MemberProbe

/-- Whether an execution of a code ends, with no race and in order, and whether
each row on the way named places of its frame. -/
def inOrder (c : SiteCode) : Option (Bool × Bool) :=
  (along c ({} : Env).unordered (fun _ _ => 0) (rowsStayLocalAt c ({} : Env).unordered) ⟨[], []⟩ fuel true []
    (Machine.start c)).map fun (ok, _, m) => (m.ended.isSome && !racesE m.trace.toList, ok)

/-- `middle` passes `argument` to `inner`, which copies what its parameter
leads to. -/
def passing (header argument : String) : SiteCode := siteCodeOf (codeOf (programOf [
  "alias exit_status = std::process::exit_status;",
  s!"fn inner(p: {header}) -> result: unit reads(p) \{", "  let v = p^;", "  return unit;", "}",
  "fn middle(r: &u64) -> result: unit reads(r) {", s!"  inner(p: {argument});", "  return unit;", "}",
  "fn main() -> status: std::process::ExitStatus pure {", "  let x = 1_u64;", "  middle(r: &x);",
  "  return exit_status(code: 0_u8);", "}"]))

#guard inOrder (passing "&u64" "r") == some (true, true)
-- `&r` names the variable `r`, so `p^` is the reference `r` holds.
#guard inOrder (passing "&u64" "&r") == some (true, false)

/-- A statement, then a call that reads what `r` leads to. -/
def before (statement : String) : Source :=
  programOf ["alias exit_status = std::process::exit_status;",
    "fn take(v: u64) -> result: unit pure {", "  return unit;", "}",
    "fn main() -> status: std::process::ExitStatus pure {", "  let x = 1_u64;", "  let y = 2_u64;", "  let r = &x;",
    statement, "  take(v: r^);", "  return exit_status(code: 0_u8);", "}"]

/-- That statement and the call as a run written by hand. -/
def byHand (statement : String) : SiteCode :=
  ⟨codeOf (before statement), [{ fn := "main", first := [3], count := 2 }]⟩

#guard Probe.SiteViews.formedB (byHand "  set y = 3_u64;")
#guard inOrder (byHand "  set y = 3_u64;") == some (true, true)
#guard Probe.SiteViews.formedB (byHand "  set r = &y;")
#guard inOrder (byHand "  set r = &y;") == some (true, false)
-- The judgment permits no site with that assignment, and the derived ones are in order.
#guard !((byHand "  set r = &y;").sites.all (sitePermitted DerivedSites.params (before "  set r = &y;")))
#guard inOrder (siteCodeOf (codeOf (before "  set r = &y;"))) == some (true, true)

end RowPlaces

namespace RowPlaces.Frozen

open Kernel OwnFixture OwnFixture.EntryStartTesting

/-! ## The caller keeps the handle [PROG-3, REF-2, SHARE-1]

The same entry reads the same number through its parameter. In one call
the number belongs to the caller, in the other to a frozen object. The
caller keeps its only handle, which the entry never reads. -/

def lines := ["fn main(r: &u64) -> status: std::process::ExitStatus reads(r) {",
  "  let y = r^;", "  return std::process::exit_status(code: 0_u8);", "}"]

def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lines))

def code : SiteCode :=
  siteCodeOf (MemberProbe.codeOf (readSource (.node "program" (CTree.toTreeList items))))

def body : Body T :=
  { params := [("r", "u64", .ref)], locals := [("y", "u64", .own)], row := [rowReads "r"],
    nodes := [nd [.init "y" (.leaf (bare (via "r")))] [1], nd [retStatus 0] []] }

#guard accepted frozenCells (fun _ _ _ => true) [body]

def ordinary : EntryStart :=
  { args := EntryArguments.passes "r" (EntryArguments.lent "k"), caller := [("k", u 5)] }

def loan : EntryStart :=
  { args := EntryArguments.passes "r" frozenValue, caller := [("k", .handle ([], 0))],
    objects := [⟨.frozen, 1, u 5, releaseWalk frozenCells "u64"⟩] }

theorem ordinary_formed : StartFormed frozenCells (some body) ordinary :=
  startFormed_of_check (callerTy := fun _ => "u64") (objectTy := fun _ => "u64")
    (by decide +kernel) (fun _ _ h => by simp [ordinary] at h)

theorem loan_formed : StartFormed frozenCells (some body) loan :=
  startFormed_of_check (callerTy := fun _ => "Shared") (objectTy := fun _ => "u64")
    (by decide +kernel) (one_walk rfl)

def run (s : EntryStart) (h : s.Formed) : Option (Bool × Bool) :=
  let c : Started SiteCode := ⟨code, s, h⟩
  (MemberProbe.along c {} (fun _ _ => 0) (rowsStayLocalAt c {}) ⟨[], []⟩ MemberProbe.fuel true []
    (Machine.start c)).map fun (ok, _, m) => (m.ended.isSome && !racesE m.trace.toList, ok)

#guard run ordinary ordinary_formed.formed == some (true, true)
#guard run loan loan_formed.formed == some (true, false)

def program : Started SiteCode := ⟨code, loan, loan_formed.formed⟩
def initial : Machine SourcePt := Machine.start program
def frame : Frame SourcePt := { point := Code.entry program, act := loan.act, origin := [] }
def strand : Strand SourcePt := { id := [], frames := [frame] }
def param : Access := { kind := .read, place := Place.binding loan.act "r" }
def value : Access := { kind := .read, place := frozenValue }

/-- In a store whose parameter holds the reference, the read of the parameter
alone selects no handle, whatever the frame keeps by a borrow. -/
private theorem unread {kept : ObjId → Prop} {store : Store} {o : ObjId}
    (atParam : store.get? param.place = some (.ref frozenValue))
    (sel : SelectsHandle kept store strand frame (ReadIn [param]) o) : False := by
  obtain ⟨p, v, read, get, has⟩ := sel.read
  have eq : p = param.place := congrArg Access.place (List.mem_singleton.mp read)
  subst eq
  rw [atParam] at get
  cases get
  exact List.not_mem_nil has

private theorem missing {o : ObjId} (sel : SelectsHandle (fun _ => False) initial.store strand frame (ReadIn [param]) o) : False :=
  unread (by decide +kernel) sel

private def startsWithReads : RowResult SourcePt → Bool
  | .ok _ es _ => (RowEvent.accesses es).take 2 == [param, value]
  | .stuck _ => false

/-- Reads of handles alone do not reach the lent value: a premise that admits
no route fails at the first step, independently of the executable check. -/
theorem reads_alone : ¬ AfterRaceFree program {} fun m : Machine SourcePt =>
    RowsKeptBy (fun _ _ _ => False) program {} m := by
  intro allRows
  have enabled : (stepBy program {} initial []).isSome = true := by decide +kernel
  obtain ⟨next, step⟩ := Option.isSome_iff_exists.mp enabled
  have free : ¬ Race initial.trace := by unfold Race; decide +kernel
  have rows := allRows initial next (.strand []) (.refl _) free step
  have first : startsWithReads (execRow strand.reach (Code.rowAt program frame.point frame.act)
      initial.store []) = true := by decide +kernel
  generalize eq : execRow strand.reach (Code.rowAt program frame.point frame.act) initial.store [] = res at first
  cases res with
  | stuck => cases first
  | ok s es ctl =>
    have taken : StepTaken program {} next initial strand.id := ⟨.refl _, next, step, .refl _⟩
    have row := rows.1 initial strand frame [] s es ctl taken List.mem_cons_self rfl rfl rfl eq
    have reads : (RowEvent.accesses es).take 2 = [param, value] := eq_of_beq first
    have split := List.take_append_drop 2 (RowEvent.accesses es)
    rw [reads] at split
    have source := row.1.1 [param] value ((RowEvent.accesses es).drop 2) split.symm
    exact ((show (SelectsHandle (fun _ => False) initial.store strand frame (ReadIn [param]) ([], 0) ∨
      False) ∧ initial.liveRoot ([], 0) frozenValue.root = true from source).1.elim missing id)

/-- The start gives the route of the entry's borrow: the caller's binding, which
the entry's row does not write. -/
theorem paths : FrozenBorrow.EntryRoutes body loan :=
  FrozenBorrow.entryRoutes_of_kept (loan_formed.kept _ rfl)

private def callerRead (e : Event) : Bool :=
  match e.kind with
  | .access a => !(a.writes && match a.place.root with | .binding act _ => act == ([], 0) | _ => false)
  | _ => true

private theorem callerReads {ws : List Place} {es : List Event} (h : es.all callerRead = true) :
    ∀ e ∈ es, FrozenBorrow.CallerWritesUnder ws e := by
  intro e he a kind writes x root
  have ok := List.all_eq_true.mp h e he
  simp [callerRead, kind, writes, root] at ok

/-- The borrow keeps the frozen object alive at every machine of the call at
which no step has written the caller's bindings. -/
theorem kept_at {m : Machine SourcePt} (reach : Reaches program {} initial m)
    (quiet : (stepEvents initial m).all callerRead = true) (live : storedHandlesLiveB m = true) :
    FrozenBorrow.Order.Keeps m [] ([], 0) := by
  obtain ⟨ls, chain⟩ := paths "r" "u64" (.ref frozenValue) List.mem_cons_self List.mem_cons_self
    frozenValue (.inl List.mem_cons_self) ([], 0) rfl
  exact ⟨ls, chain.retaining (c := program) reach (callerReads quiet)
    (storedHandlesLive_of_storedHandlesLiveB live) fun _ _ => Iff.rfl⟩

/-- The caller's binding holds the handle where the call starts. -/
theorem kept : FrozenBorrow.Order.Keeps initial [] ([], 0) :=
  kept_at (.refl _) (by decide +kernel) (by decide +kernel)

/-- It still does after the row that reads the frozen number, so the route is
there for a later read too. -/
theorem kept_after : ∃ next, stepBy program {} initial [] = some next ∧
    FrozenBorrow.Order.Keeps next [] ([], 0) := by
  have all : (stepBy program {} initial []).any (fun m =>
      (stepEvents initial m).all callerRead && storedHandlesLiveB m) = true := by decide +kernel
  cases step : stepBy program {} initial [] with
  | none => rw [step] at all; cases all
  | some next =>
    rw [step, Option.any_some, Bool.and_eq_true] at all
    exact ⟨next, rfl, kept_at (.step _ _ _ (.strand []) step (.refl _)) all.1 all.2⟩

open Kernel.RowPlaces

private def resultWrite : Access :=
  { kind := .write, place := Place.binding loan.act (binderName "y" [0]) }

private def events (a : Access) : List RowEvent :=
  [.access param none, .access a none, .access resultWrite none]

/-- Check the entire row, including the write and the transfer. -/
private def shape (a : Access) : RowResult SourcePt → Bool
  | .ok _ [.access x none, .access y none, .access z none] (.goto _) =>
    x == param && y == a && z == resultWrite
  | _ => false

private theorem complete {a : Access} {r : RowResult SourcePt} (h : shape a r = true) :
    ∃ store next, r = .ok store (events a) (.goto next) := by
  unfold shape at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨_, _, rfl⟩
  · cases h

private theorem uses {a : Access} {check : List Access → Place → Prop}
    (first : ∀ prior, check prior param.place) (second : ∀ prior, check prior a.place)
    (last : ∀ prior, check prior resultWrite.place) :
    Uses (RowEvent.accesses (events a)) [] check := by
  refine ⟨?_, by simp⟩
  intro prior b rest eq
  have mem : b ∈ [param, a, resultWrite] := by
    change b ∈ RowEvent.accesses (events a)
    rw [eq]
    simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact first prior
  · exact second prior
  · exact last prior

private theorem facts {m : Machine SourcePt} {a : Access} (next : SourcePt)
    (sel : localB [m.store] frame.act strand.reach.redirect a.place = true)
    (valid : a.claim = false) (alive : ∀ prior, Live m prior a.place)
    (word : ∀ prior, WordRead m strand frame prior a.place) :
    RowFacts m strand frame {} (events a) (.goto next) := by
  refine ⟨rfl, ?_, uses (fun _ => trivial) alive (fun _ => trivial),
    uses (by intros _ _ h; cases h) word (by intros _ _ h; cases h), trivial, ?_, ?_, ?_⟩
  · simp [events, RowEvent.validOrigin, param, resultWrite, valid]
  · intro p hp
    change p ∈ [param.place, a.place, resultWrite.place] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact localTo_of_localB (by rfl)
    · exact localTo_of_localB sel
    · exact localTo_of_localB (by rfl)
  · simp [Control.places]
  · simp [Control.passes]

private def plain : Started SiteCode := ⟨code, ordinary, ordinary_formed.formed⟩
private def lentRead : Access := { kind := .read, place := EntryArguments.lent "k" }

theorem ordinary_row :
    ∃ store es ctl, execRow strand.reach (Code.rowAt plain frame.point frame.act)
      (Machine.start plain).store [] = .ok store es ctl ∧
      RowFacts (Machine.start plain) strand frame {} es ctl ∧
      RowSources {} (Machine.start plain) strand frame es ctl := by
  have h : shape lentRead (execRow strand.reach (Code.rowAt plain frame.point frame.act)
      (Machine.start plain).store []) = true := by decide +kernel
  obtain ⟨store, next, eq⟩ := complete h
  have ok : RowFacts (Machine.start plain) strand frame {} (events lentRead) (.goto next) :=
    facts next (by decide +kernel) rfl (fun _ => trivial) (by intros _ _ bad; cases bad)
  refine ⟨store, events lentRead, .goto next, eq, ok, (row_iff ..).mpr ⟨ok, ?_⟩⟩
  apply uses <;> intros _ _ bad <;> cases bad

/-- The same row has its sources through the caller's handle, and not by reads
alone. -/
theorem loan_row :
    initial.liveRoot ([], 0) frozenValue.root = true ∧
    ∃ store es ctl, execRow strand.reach (Code.rowAt program frame.point frame.act)
      initial.store [] = .ok store es ctl ∧ RowSources {} initial strand frame es ctl ∧
      ¬ HandleSources (fun _ => False) initial strand frame (RowEvent.accesses es) ctl.guardWords := by
  have live : initial.liveRoot ([], 0) frozenValue.root = true := by decide +kernel
  have h : shape value (execRow strand.reach (Code.rowAt program frame.point frame.act)
      initial.store []) = true := by decide +kernel
  obtain ⟨store, next, eq⟩ := complete h
  have ok : RowFacts initial strand frame {} (events value) (.goto next) :=
    facts next (by decide +kernel) rfl (fun _ => live) (by intros _ _ bad; cases bad)
  refine ⟨live, store, events value, .goto next, eq, (row_iff ..).mpr ⟨ok, ?_⟩, ?_⟩
  · refine uses ?_ ?_ ?_
    · intros _ _ bad
      cases bad
    · intro _ o root
      cases root
      exact .inr kept
    · intros _ _ bad
      cases bad
  · intro reads
    have source := reads.1 [param] value [resultWrite] rfl
    exact ((show (SelectsHandle (fun _ => False) initial.store strand frame (ReadIn [param]) ([], 0) ∨
      False) ∧ initial.liveRoot ([], 0) frozenValue.root = true from source).1.elim missing id)

private theorem first_step {m : Machine SourcePt} {src : StepSource}
    (step : stepAt program {} initial src = some m) :
    m.taken = 2 ∧ ∀ st ∈ m.strands, st.mode = .run := by
  have check : (nextMachines program {} initial).all (fun n =>
      n.taken == 2 && n.strands.all fun st => match st.mode with
        | .run => true
        | _ => false) = true := by decide +kernel
  obtain ⟨size, modes⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check m (mem_nextMachines step))
  refine ⟨eq_of_beq size, fun st mem => ?_⟩
  have h := List.all_eq_true.mp modes st mem
  cases hm : st.mode <;> rw [hm] at h <;> first | rfl | cases h

private theorem before_first {u v z : Machine SourcePt} {src : StepSource} (size : z.taken = 2)
    (reach : Reaches program {} initial u) (step : stepAt program {} u src = some v)
    (rest : Reaches program {} v z) : u = initial := by
  have lt := Nat.lt_of_lt_of_le (StrandSteps.taken_lt reach step) (StrandSteps.taken_le (reach.tail step) rest)
  cases reach with
  | refl => rfl
  | step _ n _ s first way =>
    have le := StrandSteps.taken_le (Reaches.step _ _ _ s first (.refl n)) way
    rw [(first_step first).1] at le
    rw [size] at lt
    exact absurd lt (Nat.not_lt_of_ge le)

/-- The very first edge used by `reads_alone` meets the locality premise,
including tests at the destination. -/
theorem loan_local {z : Machine SourcePt} (step : stepBy program {} initial [] = some z) :
    RowsStayLocalIn program {} z := by
  have size := (first_step (src := .strand []) step).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u st f fs store es ctl taken mem _ _ frames ran
    obtain ⟨reach, v, move, rest⟩ := taken
    obtain rfl := before_first (src := .strand st.id) size reach move rest
    obtain rfl : st = strand := List.mem_singleton.mp mem
    obtain ⟨rfl, rfl⟩ := List.cons.inj (show [frame] = f :: fs from frames)
    obtain ⟨_, _, _, _, row, sources, _⟩ := loan_row
    rw [row] at ran
    cases ran
    exact sources
  · intro u v st k dest writes next reach move rest found mode
    obtain rfl := before_first size reach move rest
    obtain rfl : st = strand := List.mem_singleton.mp (mem_of_strand? found)
    cases mode
  · intro u st f fs o h seen next p taken mem mode
    obtain ⟨reach, v, move, rest⟩ := taken
    obtain rfl := before_first (src := .strand st.id) size reach move rest
    obtain rfl : st = strand := List.mem_singleton.mp mem
    cases mode
  · intro u st f fs o h seen next b reads on mem mode
    obtain ⟨reach, way⟩ := on
    cases way with
    | refl =>
      rw [(first_step (src := .strand []) step).2 st mem] at mode
      cases mode
    | step _ _ _ _ move rest =>
      obtain rfl := before_first size reach move rest
      obtain rfl : st = strand := List.mem_singleton.mp mem
      cases mode

#print axioms loan_local

/-! ### No route, and a word behind a frozen value -/

private def strayedRoots : List (Root × Held) :=
  [(param.place.root, .ref frozenValue), (.binding ([1], 0) "h", .owned (.handle ([], 0))),
    (frozenValue.root, .owned (u 5))]

/-- The entry's machine, except that the one handle of the lent object is in a
binding of another context and none is in the caller's. -/
def strayed : Machine SourcePt := { initial with store := { initial.store with roots := strayedRoots } }

/-- No handle there keeps the object for the entry's strand, though the object
is alive. -/
theorem strayed_unkept : strayed.liveRoot ([], 0) frozenValue.root = true ∧
    ¬ FrozenBorrow.Order.Keeps strayed [] ([], 0) := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨ls, held⟩
  obtain ⟨l, mem, base⟩ := held.path.chain.outer
  obtain ⟨w, stored, has⟩ := Store.handleAtRoot (held.path.links l mem).1
    (show l.obj ∈ (Held.owned (.handle l.obj)).handleList from List.mem_cons_self)
  have stored : (l.place.root, w) ∈ strayedRoots := stored
  simp only [strayedRoots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at stored
  rcases stored with ⟨_, rfl⟩ | ⟨root, _⟩ | ⟨root, _⟩
  · exact List.not_mem_nil has
  · have near := (held.origin l mem).near ([1], 0) "h" root
    exact absurd (List.isPrefixOf_iff_prefix.mpr near) (by decide +kernel)
  · rw [root] at base
    rcases base with ⟨act, name, at_⟩ | ⟨u, at_⟩
    · have at_ : Root.frozen ([], 0) = .binding act name := at_
      cases at_
    · have at_ : Root.frozen ([], 0) = .state u := at_
      cases at_

/-- The row that `loan_row` accepts has no sources there. -/
theorem strayed_refused : ∃ store es ctl, execRow strand.reach (Code.rowAt program frame.point frame.act)
    strayed.store [] = .ok store es ctl ∧ ¬ RowSources {} strayed strand frame es ctl := by
  have h : shape value (execRow strand.reach (Code.rowAt program frame.point frame.act)
      strayed.store []) = true := by decide +kernel
  obtain ⟨store, next, eq⟩ := complete h
  refine ⟨store, events value, .goto next, eq, fun sources => ?_⟩
  have source := sources.2.2.1.1 [param] value [resultWrite] rfl
  exact ((show (SelectsHandle (FrozenBorrow.Order.Keeps strayed []) strayed.store strand frame (ReadIn [param])
    ([], 0) ∨ FrozenBorrow.Order.Keeps strayed [] ([], 0)) ∧ strayed.liveRoot ([], 0) frozenValue.root = true
    from source).1.elim (unread (by decide +kernel)) strayed_unkept.2)

private def wordRoots : List (Root × Held) :=
  [(param.place.root, .ref frozenValue), ((EntryArguments.lent "k").root, .owned (.handle ([], 0))),
    (frozenValue.root, .owned (.handle ([], 1))), (.word ([], 1), .owned (u 5))]

/-- The lent frozen value is itself a handle, of a one-word cell. -/
def nestedWord : Machine SourcePt :=
  { initial with
    store := { initial.store with roots := wordRoots }
    objects := [(([], 0), { kind := .frozen, handles := 1 }), (([], 1), { kind := .word, handles := 1 })] }

def cell : Place := ⟨.word ([], 1), []⟩

/-- The caller's handle keeps the frozen value. -/
theorem nested_kept : FrozenBorrow.Order.Keeps nestedWord [] ([], 0) := by
  refine ⟨[⟨EntryArguments.lent "k", ([], 0)⟩], ⟨.first _ (.inl ⟨_, _, rfl⟩), fun l mem => ?_⟩, fun l mem u root => ?_,
    fun l mem => ?_⟩
  all_goals obtain rfl := List.mem_singleton.mp mem
  · exact ⟨show nestedWord.store.get? (EntryArguments.lent "k") = some (.owned (.handle ([], 0))) by decide +kernel,
      by decide +kernel⟩
  · have root : Root.binding ([], 0) "k" = .state u := root
    cases root
  · refine ⟨fun act name root => ?_, fun act name root => ?_⟩
    all_goals
      have root : Root.binding ([], 0) "k" = .binding act name := root
      obtain ⟨rfl, _⟩ := Root.binding.inj root
    · exact fun _ _ => Iff.rfl
    · exact List.nil_prefix

private theorem cell_live : nestedWord.liveRoot ([], 1) cell.root = true := by decide +kernel

/-- The word is read after its handle, which lies in the lent value. -/
theorem word_after_handle :
    HandleSource (FrozenBorrow.Order.Keeps nestedWord []) nestedWord strand frame [param, value] cell :=
  And.intro (SelectsHandle.field (t := ([], 0)) (p := frozenValue) (h := .owned (.handle ([], 1))) nested_kept
    (show value ∈ [param, value] from List.mem_cons_of_mem _ List.mem_cons_self) rfl (by decide +kernel)
    (show ([], 1) ∈ (Held.owned (.handle ([], 1))).handleList from List.mem_cons_self)) cell_live

/-- The route of the lent value is no source for the word: the handle in the
value has to be read. Nor can a row share that handle unread. -/
theorem word_unread :
    ¬ HandleSource (FrozenBorrow.Order.Keeps nestedWord []) nestedWord strand frame [param] cell ∧
    ∀ dest next, ¬ Control.handleSelected nestedWord
      (SelectsHandle (FrozenBorrow.Order.Keeps nestedWord []) nestedWord.store strand frame (ReadIn [param]))
      (.share ([], 1) dest next) := by
  have atParam : nestedWord.store.get? param.place = some (.ref frozenValue) := by decide +kernel
  refine ⟨fun source => ?_, fun _ _ sel => unread atParam sel⟩
  exact unread atParam (show SelectsHandle (FrozenBorrow.Order.Keeps nestedWord []) nestedWord.store strand frame
    (ReadIn [param]) ([], 1) ∧ nestedWord.liveRoot ([], 1) cell.root = true from source).1

end RowPlaces.Frozen
